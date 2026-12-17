-- Prove2me | solution 1 for FermiLeeYang.kramers_subfamily
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:21:41.568243+00:00
-- url     : https://prove2.me/submissions/de836168-b830-47e8-b8bc-fd715ea53c6e

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

open FermiLeeYang

open FermiCap.Gaussian (pauliString pauliX pauliY pauliZ majorana Qubits)

namespace A8Kr

private abbrev Site := Matrix (Fin 2) (Fin 2) ℂ

variable {n : ℕ}

private lemma string_mul (P Q : Fin n → Site) :
    pauliString P * pauliString Q = pauliString (fun k => P k * Q k) := by
  ext x y
  simp only [pauliString, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun k b => P k (x k) b * Q k b (y k))).symm

private lemma string_one :
    pauliString (fun _ : Fin n => 1) = (1 : Op n) := by
  ext x y
  simp only [pauliString, Matrix.one_apply, Fintype.prod_boole]
  split_ifs with h h' h'
  · rfl
  · exact (h' (funext h)).elim
  · exact (h (congrFun h')).elim
  · rfl

private lemma string_entry (P : Fin n → Site) (i : Fin n) (x y : Qubits n) :
    pauliString P x y = P i (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, P k (x k) (y k) :=
  (Finset.mul_prod_erase _ (fun k => P k (x k) (y k)) (Finset.mem_univ i)).symm

private def siteAt (i : Fin n) (P : Site) (k : Fin n) : Site :=
  if k < i then pauliZ else if k = i then P else 1

private def jw (i : Fin n) (P : Site) : Op n := pauliString (siteAt i P)

private def lower : Site := !![0, 1; 0, 0]

private lemma lower_eq :
    lower = (1 / 2 : ℂ) • (pauliX + Complex.I • pauliY) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [lower, pauliX, pauliY, Complex.I_mul_I]

private lemma ann_jw (i : Fin n) : ann n i = jw i lower := by
  have he : majorana n ⟨2 * i.val, by omega⟩ = jw i pauliX := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff]
  have ho : majorana n ⟨2 * i.val + 1, by omega⟩ = jw i pauliY := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff, show (2 * i.val + 1) / 2 = i.val by omega,
      show (2 * i.val + 1) % 2 = 1 by omega]
  rw [ann, GaussTesting.annihilator, he, ho]
  ext x y
  simp only [jw, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, string_entry _ i x y]
  have h (P : Site) : (∏ k ∈ Finset.univ.erase i, siteAt i P k (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, siteAt i lower k (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [siteAt, (Finset.mem_erase.mp hk).1]
  rw [h pauliX, h pauliY]
  simp only [siteAt, lt_self_iff_false, ↓reduceIte, lower_eq, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private lemma cre_jw (i : Fin n) : cre n i = jw i lowerᴴ := by
  have hZ : pauliZᴴ = pauliZ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ]
  have h (k : Fin n) : (siteAt i lower k)ᴴ = siteAt i lowerᴴ k := by
    unfold siteAt
    split_ifs <;> simp [hZ]
  rw [cre, ann_jw]
  ext x y
  simp only [jw, pauliString, Matrix.conjTranspose_apply, star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun M : Site => M (x k) (y k)) (h k)

private lemma z_sq : pauliZ * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, pauliZ]

private lemma jw_same (i : Fin n) (P Q : Site) (c : ℂ) (hc : P * Q + Q * P = c • (1 : Site)) :
    jw i P * jw i Q + jw i Q * jw i P = c • (1 : Op n) := by
  have h (A B : Site) (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i A k * siteAt i B k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i <;> simp [siteAt, hki, (Finset.mem_erase.mp hk).1, z_sq]
  rw [jw, jw, string_mul, string_mul, ← string_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, string_entry _ i x y, h]
  rw [← add_mul]
  simpa [siteAt, mul_assoc] using
    congrArg (fun M : Site => M (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k)) hc

private lemma jw_lt {i j : Fin n} (hij : i < j) (P Q : Site)
    (hP : P * pauliZ + pauliZ * P = 0) :
    jw i P * jw j Q + jw j Q * jw i P = 0 := by
  have h (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i P k * siteAt j Q k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (siteAt j Q k * siteAt i P k) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i
    · simp [siteAt, hki, lt_trans hki hij]
    · simp [siteAt, hki, (Finset.mem_erase.mp hk).1]
  rw [jw, jw, string_mul, string_mul]
  ext x y
  simp only [Matrix.add_apply, string_entry _ i x y, h, Matrix.zero_apply]
  rw [← add_mul]
  have hi := congrArg (fun M : Site => M (x i) (y i)) hP
  simp only [Matrix.add_apply, Matrix.zero_apply] at hi
  simp [siteAt, hij, hi]

private lemma jw_sum (v w : Fin n → ℂ) (P Q : Site) (c : ℂ)
    (hP : P * pauliZ + pauliZ * P = 0) (hQ : Q * pauliZ + pauliZ * Q = 0)
    (hc : P * Q + Q * P = c • (1 : Site)) :
    (∑ i, v i • jw i P) * (∑ j, w j • jw j Q) +
      (∑ j, w j • jw j Q) * (∑ i, v i • jw i P) = ((v ⬝ᵥ w) * c) • (1 : Op n) := by
  have h (i j : Fin n) : jw i P * jw j Q + jw j Q * jw i P =
      if i = j then c • (1 : Op n) else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, jw_lt hij _ _ hP]
    · rw [if_pos rfl, jw_same i P Q c hc]
    · rw [if_neg hij.ne', add_comm, jw_lt hij _ _ hQ]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, dotProduct,
    Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [smul_mul_smul_comm, mul_comm (w _) (v i), ← smul_add, h]
  simp [smul_ite, smul_smul]

private lemma lower_z : lower * pauliZ + pauliZ * lower = 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [lower, pauliZ]

private lemma ann_sum (v : Fin n → ℂ) : annV v = ∑ i, (star v) i • jw i lower := by
  simp [annV, creV, cre, Matrix.conjTranspose_sum, ann_jw]

private lemma ann_cre (v w : Fin n → ℂ) :
    annV v * creV w + creV w * annV v = (star v ⬝ᵥ w) • (1 : Op n) := by
  have hz : lowerᴴ * pauliZ + pauliZ * lowerᴴ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, lower, pauliZ]
  have hc : lower * lowerᴴ + lowerᴴ * lower = (1 : ℂ) • (1 : Site) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [lower]
  simp only [ann_sum, creV, cre_jw]
  rw [jw_sum _ _ _ _ 1 lower_z hz hc, mul_one]

private lemma ann_ann (v w : Fin n → ℂ) :
    annV v * annV w + annV w * annV v = 0 := by
  have hc : lower * lower + lower * lower = (0 : ℂ) • (1 : Site) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower]
  rw [ann_sum, ann_sum, jw_sum _ _ _ _ 0 lower_z lower_z hc, mul_zero, zero_smul]

private lemma cre_cre (v w : Fin n → ℂ) :
    creV v * creV w + creV w * creV v = 0 := by
  simpa [annV] using congrArg Matrix.conjTranspose (ann_ann w v)

private lemma sq_zero (A : Op n) (h : A * A + A * A = 0) : A * A = 0 := by
  ext x y
  simpa using congrArg (fun M : Op n => M x y) h


section JMatrix

variable {N' : ℕ}

/-- The partner mode `(k, α) ↦ (k, 1 - α)`. -/
def bar (x : Fin N' × Fin 2) : Fin N' × Fin 2 := (x.1, if x.2 = 0 then 1 else 0)

lemma bar_bar (x : Fin N' × Fin 2) : bar (bar x) = x := by
  obtain ⟨k, α⟩ := x
  fin_cases α <;> rfl

/-- The involution `bar` as an equivalence. -/
def barEquiv : (Fin N' × Fin 2) ≃ (Fin N' × Fin 2) := ⟨bar, bar, bar_bar, bar_bar⟩

lemma bar_inj {x y : Fin N' × Fin 2} : bar x = bar y ↔ x = y := by
  constructor
  · intro h
    rw [← bar_bar x, h, bar_bar]
  · rintro rfl
    rfl

/-- The sign `s_(k,0) = -1`, `s_(k,1) = 1`. -/
def sg (x : Fin N' × Fin 2) : ℂ := if x.2 = 0 then -1 else 1

lemma sg_bar (x : Fin N' × Fin 2) : sg (bar x) = - sg x := by
  obtain ⟨k, α⟩ := x
  fin_cases α <;> simp [sg, bar]

lemma sg_sq (x : Fin N' × Fin 2) : sg x * sg x = 1 := by
  unfold sg
  split_ifs <;> norm_num

lemma star_sg (x : Fin N' × Fin 2) : star (sg x) = sg x := by
  unfold sg
  split_ifs <;> simp

lemma J_apply (u z : Fin N' × Fin 2) :
    timeRevJ (Fin N') u z = if z = bar u then - sg u else 0 := by
  obtain ⟨k, α⟩ := u
  obtain ⟨k', β⟩ := z
  simp only [timeRevJ, kroneckerMap_apply, one_apply, bar, sg, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    fin_cases α <;> fin_cases β <;> simp
  · simp [hk, Ne.symm hk]

lemma J_mul_apply (X : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ) (u v : Fin N' × Fin 2) :
    (timeRevJ (Fin N') * X) u v = - sg u * X (bar u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bar u)]
  · rw [J_apply, if_pos rfl]
  · intro z _ hz
    rw [J_apply, if_neg hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_J_apply (X : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ) (u v : Fin N' × Fin 2) :
    (X * timeRevJ (Fin N')) u v = X u (bar v) * sg v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bar v)]
  · rw [J_apply, if_pos (bar_bar v).symm, sg_bar, neg_neg]
  · intro z _ hz
    rw [J_apply, if_neg (fun h => hz (by rw [h, bar_bar])), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_Jt_apply (X : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ) (u v : Fin N' × Fin 2) :
    (X * (timeRevJ (Fin N'))ᵀ) u v = X u (bar v) * (- sg v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bar v)]
  · rw [transpose_apply, J_apply, if_pos rfl]
  · intro z _ hz
    rw [transpose_apply, J_apply, if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end JMatrix


section Fock

variable {N' : ℕ}

local notation "eJW" => (finProdFinEquiv : Fin N' × Fin 2 ≃ Fin (N' * 2))

lemma creV_basisVec {N : ℕ} (i : Fin N) : creV (basisVec i) = cre N i := by
  simp [creV, basisVec, Pi.single_apply]

lemma annV_basisVec {N : ℕ} (i : Fin N) : annV (basisVec i) = ann N i := by
  simp only [annV, creV_basisVec, cre, conjTranspose_conjTranspose]

lemma car (x y : Fin N' × Fin 2) :
    annAt eJW x * creAt eJW y = (if x = y then (1 : ℂ) else 0) • (1 : Op (N' * 2)) -
      creAt eJW y * annAt eJW x := by
  have h := ann_cre (basisVec (eJW x)) (basisVec (eJW y))
  rw [annV_basisVec, creV_basisVec] at h
  have hd : star (basisVec (eJW x)) ⬝ᵥ basisVec (eJW y) = if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp [basisVec, dotProduct, Pi.single_apply]
    · have : (finProdFinEquiv : Fin N' × Fin 2 ≃ Fin (N' * 2)) x ≠
          (finProdFinEquiv : Fin N' × Fin 2 ≃ Fin (N' * 2)) y := fun h => hxy (Equiv.injective _ h)
      simp [basisVec, dotProduct, Pi.single_apply, hxy, Ne.symm this]
  rw [hd] at h
  unfold annAt creAt
  rw [← h]
  abel

lemma kram_eq (x : Fin N' × Fin 2) :
    kramersModes N' x = ((Real.sqrt 2 : ℂ))⁻¹ • (annAt eJW x + sg x • creAt eJW (bar x)) := by
  obtain ⟨k, α⟩ := x
  fin_cases α
  · simp [kramersModes, sg, bar, sub_eq_add_neg]
  · simp [kramersModes, sg, bar, add_comm]

lemma kram_adj (x : Fin N' × Fin 2) :
    (kramersModes N' x)ᴴ =
      ((Real.sqrt 2 : ℂ))⁻¹ • (creAt eJW x + sg x • annAt eJW (bar x)) := by
  rw [kram_eq, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, star_sg]
  have h1 : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h2 : (annAt eJW x)ᴴ = creAt eJW x := rfl
  have h3 : (creAt eJW (bar x))ᴴ = annAt eJW (bar x) := by
    simp only [creAt, annAt, cre, conjTranspose_conjTranspose]
  rw [h1, h2, h3]

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma bb_term (B : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ) (x y : Fin N' × Fin 2) :
    (B * timeRevJ (Fin N')) x y • ((kramersModes N' x)ᴴ * kramersModes N' y) =
      (1 / 2 : ℂ) • ((B x (bar y) * sg y) • (creAt eJW x * annAt eJW y) +
        ((B x (bar y) * sg y) * sg y) • (creAt eJW x * creAt eJW (bar y)) +
        ((B x (bar y) * sg y) * sg x) • (annAt eJW (bar x) * annAt eJW y) +
        ((B x (bar y) * sg y) * (sg x * sg y)) • ((if x = y then (1 : ℂ) else 0) • (1 : Op (N' * 2))) -
        ((B x (bar y) * sg y) * (sg x * sg y)) • (creAt eJW (bar y) * annAt eJW (bar x))) := by
  have hc : annAt eJW (bar x) * creAt eJW (bar y) =
      (if x = y then (1 : ℂ) else 0) • (1 : Op (N' * 2)) - creAt eJW (bar y) * annAt eJW (bar x) := by
    rw [car]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [if_neg (fun h => hxy (bar_inj.mp h)), if_neg hxy]
  rw [mul_J_apply, kram_adj, kram_eq, smul_mul_smul_comm, sqrt2_inv_sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc]
  module

lemma fock_part (B : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ)
    (R2 : ∀ x y, B y x = - B x y)
    (R3 : ∀ x y, star (B x y) = sg x * sg y * B (bar x) (bar y)) :
    H0 (0 : Matrix (Fin (N' * 2)) (Fin (N' * 2)) ℂ) (B.reindex finProdFinEquiv finProdFinEquiv) =
      (-(1 / 2 : ℂ) * (B * timeRevJ (Fin N')).trace) • (1 : Op (N' * 2)) +
        ∑ x, ∑ y, (B * timeRevJ (Fin N')) x y • ((kramersModes N' x)ᴴ * kramersModes N' y) := by
  have hL : H0 (0 : Matrix (Fin (N' * 2)) (Fin (N' * 2)) ℂ)
      (B.reindex finProdFinEquiv finProdFinEquiv) =
      (1 / 2 : ℂ) • (∑ x, ∑ y, B x y • (creAt eJW x * creAt eJW y) +
        ∑ x, ∑ y, star (B x y) • (annAt eJW y * annAt eJW x)) := by
    unfold H0
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    congr 1
    rw [← Finset.sum_add_distrib, ← Equiv.sum_comp eJW]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib, ← Equiv.sum_comp eJW]
    apply Finset.sum_congr rfl
    intro y _
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, creAt, annAt]
  have I1 : ∑ x, ∑ y, ((B x (bar y) * sg y) * (sg x * sg y)) •
      (creAt eJW (bar y) * annAt eJW (bar x)) =
      ∑ x, ∑ y, (B x (bar y) * sg y) • (creAt eJW x * annAt eJW y) := by
    rw [Finset.sum_comm, ← Equiv.sum_comp barEquiv]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Equiv.sum_comp barEquiv]
    apply Finset.sum_congr rfl
    intro x _
    simp only [barEquiv, Equiv.coe_fn_mk, bar_bar, sg_bar]
    congr 1
    rw [R2 y (bar x)]
    have := sg_sq y
    linear_combination (B y (bar x) * sg x) * this
  have I2 : ∑ x, ∑ y, ((B x (bar y) * sg y) * sg y) • (creAt eJW x * creAt eJW (bar y)) =
      ∑ x, ∑ y, B x y • (creAt eJW x * creAt eJW y) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp barEquiv]
    apply Finset.sum_congr rfl
    intro y _
    simp only [barEquiv, Equiv.coe_fn_mk, bar_bar, sg_bar]
    congr 1
    have := sg_sq y
    linear_combination (B x y) * this
  have I3 : ∑ x, ∑ y, ((B x (bar y) * sg y) * sg x) • (annAt eJW (bar x) * annAt eJW y) =
      ∑ x, ∑ y, star (B x y) • (annAt eJW y * annAt eJW x) := by
    conv_rhs => rw [Finset.sum_comm, ← Equiv.sum_comp barEquiv]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [barEquiv, Equiv.coe_fn_mk]
    congr 1
    rw [R3, bar_bar, sg_bar, R2 x (bar y)]
    ring
  have I4 : ∑ x, ∑ y, ((B x (bar y) * sg y) * (sg x * sg y)) •
      ((if x = y then (1 : ℂ) else 0) • (1 : Op (N' * 2))) =
      (B * timeRevJ (Fin N')).trace • (1 : Op (N' * 2)) := by
    rw [Matrix.trace, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, one_smul, Matrix.diag_apply, mul_J_apply]
      congr 1
      have := sg_sq x
      linear_combination (B x (bar x) * sg x) * this
    · intro y _ hy
      rw [if_neg (Ne.symm hy), zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ x) h
  simp_rw [bb_term]
  simp only [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hL, I1, I2, I3, I4]
  module

end Fock

end A8Kr

open A8Kr in
/-- **Section 1.4, Kramers-invariant pairing subfamily** (Eqs. (22)–(24)). Let `N = 2N′` modes be
grouped in pairs `(j, 0), (j, 1)` (Jordan–Wigner modes `2j, 2j+1`), and let `A = 0` and `B` be
antisymmetric with `B = J B* Jᵀ`, `J = I ⊗ iσ^y`. With the modes `b` of Eq. (23) and `h = BJ`:
`H₀ = λ I + Σ_{i,j} h_ij b_i† b_j` with `λ = −½ Tr h`; `h` is Hermitian; and `Θ = JK` satisfies
`Θ² = J J* = −I` and `ΘhΘ⁻¹ = J h* J⁻¹ = h` (arXiv:2609.23942v2, Section 1.4, Eqs. (22)–(24), p. 8). -/
theorem solution (N' : ℕ) (B : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ)
    (hB : Bᵀ = -B) (hBJ : B = timeRevJ (Fin N') * B.map star * (timeRevJ (Fin N'))ᵀ) :
    H0 (0 : Matrix (Fin (N' * 2)) (Fin (N' * 2)) ℂ) (B.reindex finProdFinEquiv finProdFinEquiv) =
        (-(1 / 2 : ℂ) * (B * timeRevJ (Fin N')).trace) • (1 : Op (N' * 2)) +
          ∑ x, ∑ y, (B * timeRevJ (Fin N')) x y •
            ((kramersModes N' x)ᴴ * kramersModes N' y) ∧
      (B * timeRevJ (Fin N')).IsHermitian ∧
      timeRevJ (Fin N') * (timeRevJ (Fin N')).map star = -1 ∧
      timeRevJ (Fin N') * (B * timeRevJ (Fin N')).map star * (timeRevJ (Fin N'))⁻¹ =
        B * timeRevJ (Fin N') := by
  -- entrywise forms of the hypotheses
  have R2 : ∀ x y, B y x = - B x y := by
    intro x y
    have := congrFun (congrFun hB x) y
    simpa using this
  have R3 : ∀ x y, star (B x y) = sg x * sg y * B (bar x) (bar y) := by
    intro x y
    have h := congrFun (congrFun hBJ (bar x)) (bar y)
    rw [mul_Jt_apply, J_mul_apply, Matrix.map_apply, bar_bar, bar_bar, sg_bar, sg_bar] at h
    have hx := sg_sq x
    have hy := sg_sq y
    calc star (B x y) = (sg x * sg x) * (sg y * sg y) * star (B x y) := by rw [hx, hy]; ring
      _ = sg x * sg y * (-(-sg x) * star (B x y) * -(-sg y)) := by ring
      _ = sg x * sg y * B (bar x) (bar y) := by rw [← h]
  have hJJt : timeRevJ (Fin N') * (timeRevJ (Fin N'))ᵀ = 1 := by
    ext u v
    rw [mul_Jt_apply, J_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, if_pos rfl]
      have := sg_sq u
      linear_combination this
    · rw [if_neg (fun h => huv (bar_inj.mp h).symm), if_neg huv, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fock_part B R2 R3
  · -- Hermiticity of `h = BJ`
    ext x y
    rw [conjTranspose_apply, mul_J_apply, mul_J_apply, star_mul', star_sg, R3, bar_bar, sg_bar,
      R2 (bar y) x]
    have := sg_sq x
    linear_combination (-(sg y) * B (bar y) x) * this
  · -- `J J* = -1`
    ext u v
    rw [J_mul_apply, Matrix.map_apply, J_apply, bar_bar, sg_bar, neg_neg, Matrix.neg_apply,
      Matrix.one_apply]
    by_cases huv : v = u
    · subst huv
      rw [if_pos rfl, if_pos rfl, star_sg]
      have := sg_sq v
      linear_combination -this
    · rw [if_neg huv, if_neg (Ne.symm huv), star_zero, mul_zero, neg_zero]
  · -- `J h* J⁻¹ = h`
    rw [Matrix.inv_eq_right_inv hJJt]
    ext u v
    rw [mul_Jt_apply, J_mul_apply, Matrix.map_apply, mul_J_apply, mul_J_apply, bar_bar,
      star_mul', star_sg, R3, bar_bar, sg_bar, sg_bar]
    have hu := sg_sq u
    have hv := sg_sq v
    linear_combination (B u (bar v) * sg v * sg v * sg v) * hu + (B u (bar v) * sg v) * hv
