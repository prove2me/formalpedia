-- Prove2me | solution 1 for RealTsirelson.proposition_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:38:52.656326+00:00
-- url     : https://prove2.me/submissions/ea3ca588-f7e8-405f-bec8-f51e5ed3b300

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Theorems.hex_12.hex_d5.Thm_RealTsirelson_theorem_17

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson

private lemma rt22_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt22_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt22_apply, RealQT.I2, RealQT.J2]

private lemma rt22_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt22_apply, RealQT.I2, RealQT.J2]

private lemma rt22_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt22_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt22_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt22_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt22_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt22_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt22_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt22_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt22_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt22_apply, rt22_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt22_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt22_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt22_10] using this

private lemma rt22_J {ι : Type*} [DecidableEq ι] :
    RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ) = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt22_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

private lemma rt22_neg {ι : Type*} (Xc : Matrix ι ι ℂ) : RealQT.stdMap (-Xc) = -RealQT.stdMap Xc := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, rt22_apply, Complex.neg_re, Complex.neg_im]
  ring

private lemma rt22_JdT {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ = -Jd ι := by
  rw [show Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) from rt22_J, ← rt22_conjTranspose,
    ← rt22_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_I, neg_smul]

private lemma rt22_JdJd {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * Jd ι = -1 := by
  rw [show Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) from rt22_J, ← rt22_mul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I, neg_one_smul, rt22_neg, rt22_one]

private lemma rt22_JdTJd {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ * Jd ι = 1 := by
  rw [rt22_JdT, neg_mul, rt22_JdJd, neg_neg]

private lemma rt22_JdJdT {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * (Jd ι)ᵀ = 1 := by
  rw [rt22_JdT, mul_neg, rt22_JdJd, neg_neg]

/-- The parity is an involution. -/
private lemma rt22_PP (m : ℕ) : parity m * parity m = 1 := by
  rw [parity, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext n
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma rt22_PH (m : ℕ) : (parity m)ᴴ = parity m := by
  rw [parity, Matrix.diagonal_conjTranspose]
  congr 1
  funext n
  simp

private lemma rt22_Pmem (m : ℕ) : parity m ∈ Matrix.unitaryGroup (Fock m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rt22_PH, rt22_PP]

/-- The parity representation of `ℤ₂`. -/
private noncomputable def rt22U (m : ℕ) : Multiplicative (ZMod 2) →* Matrix.unitaryGroup (Fock m) ℂ where
  toFun k := (⟨parity m, rt22_Pmem m⟩ : Matrix.unitaryGroup (Fock m) ℂ) ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' := by
    intro x y
    have hP2 : (⟨parity m, rt22_Pmem m⟩ : Matrix.unitaryGroup (Fock m) ℂ) ^ 2 = 1 := by
      rw [sq]
      exact Subtype.ext (rt22_PP m)
    have hmod : ∀ n : ℕ, (⟨parity m, rt22_Pmem m⟩ : Matrix.unitaryGroup (Fock m) ℂ) ^ (n % 2) =
        (⟨parity m, rt22_Pmem m⟩ : Matrix.unitaryGroup (Fock m) ℂ) ^ n := by
      intro n
      conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, hP2, one_pow, mul_one]
    simp only [toAdd_mul]
    rw [ZMod.val_add, hmod, pow_add]

private lemma rt22U_cases (m ℓ : ℕ) (g : Multiplicative (ZMod 2)) :
    ((rt22U m g : Matrix (Fock m) (Fock m) ℂ) = 1 ∧ (rt22U ℓ g : Matrix (Fock ℓ) (Fock ℓ) ℂ) = 1) ∨
      ((rt22U m g : Matrix (Fock m) (Fock m) ℂ) = parity m ∧
        (rt22U ℓ g : Matrix (Fock ℓ) (Fock ℓ) ℂ) = parity ℓ) := by
  simp only [rt22U, MonoidHom.coe_mk, OneHom.coe_mk]
  generalize Multiplicative.toAdd g = a
  have ha : a.val < 2 := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h <;> rw [h]
  · left; simp
  · right; simp

private lemma rt22U_gen (m : ℕ) :
    (rt22U m (Multiplicative.ofAdd 1) : Matrix (Fock m) (Fock m) ℂ) = parity m := by
  have v1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  simp [rt22U, v1]

private lemma rt22_rP (m : ℕ) : realParity m * realParity m = 1 := by
  rw [realParity, ← rt22_mul, rt22_PP, rt22_one]

private lemma rt22_rPT (m : ℕ) : (realParity m)ᵀ = realParity m := by
  rw [realParity, ← rt22_conjTranspose, rt22_PH]

/-- Commuting with an involution `P` is the same as being fixed by `P(·)P`. -/
private lemma rt22_comm_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (P Y : Matrix n n R) (hP : P * P = 1) : P * Y * P = Y ↔ P * Y = Y * P := by
  constructor
  · intro h
    calc P * Y = P * Y * (P * P) := by rw [hP, Matrix.mul_one]
      _ = (P * Y * P) * P := by simp only [Matrix.mul_assoc]
      _ = Y * P := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, hP, Matrix.mul_one]

private lemma rt22_JcommT {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    Jd ι * Y * (Jd ι)ᵀ = Y ↔ Jd ι * Y = Y * Jd ι := by
  constructor
  · intro h
    calc Jd ι * Y = Jd ι * Y * ((Jd ι)ᵀ * Jd ι) := by rw [rt22_JdTJd, Matrix.mul_one]
      _ = (Jd ι * Y * (Jd ι)ᵀ) * Jd ι := by simp only [Matrix.mul_assoc]
      _ = Y * Jd ι := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, rt22_JdJdT, Matrix.mul_one]

private lemma rt22_St (m : ℕ) : StFIT m = StInv (rt22U m) := by
  ext ρ
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, fun g => ?_⟩
    rcases rt22U_cases m m g with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · simp
    · rw [Matrix.star_eq_conjTranspose, rt22_PH, (rt22_comm_iff _ _ (rt22_PP m)).mpr hc]
  · rintro ⟨hd, hfix⟩
    refine ⟨hd, (rt22_comm_iff _ _ (rt22_PP m)).mp ?_⟩
    have := hfix (Multiplicative.ofAdd 1)
    rwa [rt22U_gen, Matrix.star_eq_conjTranspose, rt22_PH] at this

private lemma rt22_Eff (m : ℕ) : EffFIT m = EffInv (rt22U m) := by
  ext ρ
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, fun g => ?_⟩
    rcases rt22U_cases m m g with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · simp
    · rw [Matrix.star_eq_conjTranspose, rt22_PH, (rt22_comm_iff _ _ (rt22_PP m)).mpr hc]
  · rintro ⟨hd, hfix⟩
    refine ⟨hd, (rt22_comm_iff _ _ (rt22_PP m)).mp ?_⟩
    have := hfix (Multiplicative.ofAdd 1)
    rwa [rt22U_gen, Matrix.star_eq_conjTranspose, rt22_PH] at this

private lemma rt22_orth (m : ℕ) (g : Multiplicative (ZMod 2)) :
    orthRep (rt22U m) g = 1 ∨ orthRep (rt22U m) g = realParity m := by
  rcases rt22U_cases m m g with ⟨h1, -⟩ | ⟨h1, -⟩
  · left; rw [orthRep, h1, rt22_one]
  · right; rw [orthRep, h1, realParity]

private lemma rt22_orth2 (m ℓ : ℕ) (g : Multiplicative (ZMod 2)) :
    (orthRep (rt22U m) g = 1 ∧ orthRep (rt22U ℓ) g = 1) ∨
      (orthRep (rt22U m) g = realParity m ∧ orthRep (rt22U ℓ) g = realParity ℓ) := by
  rcases rt22U_cases m ℓ g with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [orthRep, orthRep, h1, h2, rt22_one, rt22_one]; exact ⟨rfl, rfl⟩
  · right; rw [orthRep, orthRep, h1, h2]; exact ⟨rfl, rfl⟩

private lemma rt22_orth_gen (m : ℕ) : orthRep (rt22U m) (Multiplicative.ofAdd 1) = realParity m := by
  rw [orthRep, rt22U_gen, realParity]

private lemma rt22_symm {n : Type*} [Fintype n] (σ : Matrix n n ℝ) (h : σ.PosSemidef) :
    σᵀ = σ := by
  have := h.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

private lemma rt22_fixedR (m : ℕ) (σ : Matrix (Fin 2 × Fock m) (Fin 2 × Fock m) ℝ) :
    σ ∈ fixedR (rt22U m) ↔ Jd (Fock m) * σ = σ * Jd (Fock m) ∧
      realParity m * σ = σ * realParity m := by
  constructor
  · rintro ⟨hg, hJ⟩
    refine ⟨(rt22_JcommT σ).mp hJ, (rt22_comm_iff _ _ (rt22_rP m)).mp ?_⟩
    have := hg (Multiplicative.ofAdd 1)
    rwa [rt22_orth_gen, rt22_rPT] at this
  · rintro ⟨hJ, hP⟩
    refine ⟨fun g => ?_, (rt22_JcommT σ).mpr hJ⟩
    rcases rt22_orth m g with h | h <;> rw [h]
    · simp
    · rw [rt22_rPT, (rt22_comm_iff _ _ (rt22_rP m)).mpr hP]

private lemma rt22_SR (m : ℕ) : SR (rt22U m) = SFITR m := by
  ext σ
  constructor
  · rintro ⟨hfix, -, hpsd, htr⟩
    exact ⟨⟨hpsd, htr⟩, ((rt22_fixedR m σ).mp hfix).1, ((rt22_fixedR m σ).mp hfix).2⟩
  · rintro ⟨⟨hpsd, htr⟩, hJ, hP⟩
    exact ⟨(rt22_fixedR m σ).mpr ⟨hJ, hP⟩, rt22_symm σ hpsd, hpsd, htr⟩

private lemma rt22_ER (m : ℕ) : ER (rt22U m) = EFITR m := by
  ext σ
  constructor
  · rintro ⟨hfix, -, hpsd, h1⟩
    exact ⟨⟨hpsd, h1⟩, ((rt22_fixedR m σ).mp hfix).1, ((rt22_fixedR m σ).mp hfix).2⟩
  · rintro ⟨⟨hpsd, h1⟩, hJ, hP⟩
    exact ⟨(rt22_fixedR m σ).mpr ⟨hJ, hP⟩, rt22_symm σ hpsd, hpsd, h1⟩

private lemma rt22_Chan (m ℓ : ℕ) : ChanFIT m ℓ = ChanInv (rt22U m) (rt22U ℓ) := by
  ext Φ
  constructor
  · rintro ⟨hc, hP⟩
    refine ⟨hc, fun g X => ?_⟩
    rcases rt22U_cases m ℓ g with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · simp
    · rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, rt22_PH, rt22_PH, hP]
  · rintro ⟨hc, heq⟩
    refine ⟨hc, fun X => ?_⟩
    have := heq (Multiplicative.ofAdd 1) X
    rw [rt22U_gen, rt22U_gen, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, rt22_PH,
      rt22_PH] at this
    exact this.symm

private lemma rt22_CR (m ℓ : ℕ) : CR (rt22U m) (rt22U ℓ) = CFITR m ℓ := by
  ext Φ
  constructor
  · rintro ⟨⟨hO, hJ⟩, hc⟩
    refine ⟨hc, fun X => ?_, fun X => ?_⟩
    · have := hJ (Jd (Fock m) * X * (Jd (Fock m))ᵀ)
      have e : (Jd (Fock m))ᵀ * (Jd (Fock m) * X * (Jd (Fock m))ᵀ) * Jd (Fock m) = X := by
        simp only [← Matrix.mul_assoc]
        rw [rt22_JdTJd, Matrix.one_mul, Matrix.mul_assoc, rt22_JdTJd, Matrix.mul_one]
      rw [e] at this
      exact this
    · have := hO (Multiplicative.ofAdd 1) (realParity m * X * realParity m)
      rw [rt22_orth_gen, rt22_orth_gen, rt22_rPT, rt22_rPT] at this
      have e : realParity m * (realParity m * X * realParity m) * realParity m = X := by
        simp only [← Matrix.mul_assoc]
        rw [rt22_rP, Matrix.one_mul, Matrix.mul_assoc, rt22_rP, Matrix.mul_one]
      rw [e] at this
      exact this
  · rintro ⟨hc, hJ, hP⟩
    refine ⟨⟨fun g X => ?_, fun X => ?_⟩, hc⟩
    · rcases rt22_orth2 m ℓ g with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp
      · rw [h1, h2, rt22_rPT, rt22_rPT, hP]
        simp only [← Matrix.mul_assoc]
        rw [rt22_rP, Matrix.one_mul, Matrix.mul_assoc, rt22_rP, Matrix.mul_one]
    · rw [hJ]
      simp only [← Matrix.mul_assoc]
      rw [rt22_JdJdT, Matrix.one_mul, Matrix.mul_assoc, rt22_JdJdT, Matrix.mul_one]

/-- **Proposition 22** (operational equivalence of fermionic information theory and its
realification, arXiv:2610.06767v1, p. 42; channel clause corrected). For `m, ℓ` modes:
(a) `ρ ↦ ½Γ(ρ)` is a bijection from the parity-invariant FIT states (160a) onto (189a);
(b) `E ↦ Γ(E)` is a bijection from the parity-invariant FIT effects (160b) onto (189b);
(c1) every parity-equivariant FIT channel (160c) is realified by a channel in (189c),
`Φ̃ ∘ Γ = Γ ∘ Φ`; (c2) every `J`-linear channel in (189c) realifies exactly one channel in (160c);
(d) probabilities are preserved: `Re Tr[ρ E] = Tr[½Γ(ρ) Γ(E)]` and
`Re Tr[E Φ(ρ)] = Tr[Γ(E) Φ̃(½Γ(ρ))]` whenever `Φ̃` realifies `Φ`;
(e) locality is preserved: for disjoint regions `I, K` and homogeneous `X ∈ A(I)_p`,
`Y ∈ A(K)_q`, `Γ(X) Γ(Y) = (−1)^{pq} Γ(Y) Γ(X)`. -/
private def rt22Sg {m : ℕ} (j : Fin m) (n : Fock m) : ℂ :=
  ∏ k ∈ Finset.univ.filter (fun k => k < j), (-1 : ℂ) ^ (n k).val

private lemma rt22Sg_congr {m : ℕ} (j : Fin m) (n n' : Fock m) (h : ∀ k, k < j → n k = n' k) :
    rt22Sg j n = rt22Sg j n' := by
  unfold rt22Sg
  apply Finset.prod_congr rfl
  intro k hk
  rw [h k (Finset.mem_filter.mp hk).2]

private lemma rt22Sg_sq {m : ℕ} (j : Fin m) (n : Fock m) : rt22Sg j n * rt22Sg j n = 1 := by
  unfold rt22Sg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  rw [← mul_pow]
  norm_num

private lemma rt22Sg_star {m : ℕ} (j : Fin m) (n : Fock m) : star (rt22Sg j n) = rt22Sg j n := by
  unfold rt22Sg
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp

private lemma rt22Sg_update_lt {m : ℕ} (i j : Fin m) (hij : i < j) (n : Fock m) (b : Fin 2) :
    rt22Sg j (Function.update n i b) * (-1 : ℂ) ^ (n i).val = rt22Sg j n * (-1 : ℂ) ^ b.val := by
  unfold rt22Sg
  have hi : i ∈ Finset.univ.filter (fun k => k < j) := by simp [hij]
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have : ∏ k ∈ (Finset.univ.filter (fun k => k < j)).erase i,
      (-1 : ℂ) ^ ((Function.update n i b) k).val =
      ∏ k ∈ (Finset.univ.filter (fun k => k < j)).erase i, (-1 : ℂ) ^ (n k).val := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

private lemma rt22Sg_update_ge {m : ℕ} (i j : Fin m) (hij : j ≤ i) (n : Fock m) (b : Fin 2) :
    rt22Sg j (Function.update n i b) = rt22Sg j n :=
  rt22Sg_congr j _ _ (fun k hk => Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hk hij)) _ _)

private lemma rt22f_ann_apply {m : ℕ} (j : Fin m) (n n' : Fock m) :
    annihilation m j n n' = if n' j = 1 ∧ n = Function.update n' j 0 then rt22Sg j n' else 0 := by
  simp only [annihilation, Matrix.of_apply]
  by_cases h : n' j = 1 ∧ n = Function.update n' j 0
  · rw [if_pos h]
    obtain ⟨h1, rfl⟩ := h
    rw [if_pos ⟨fun k hk => Function.update_of_ne hk _ _, Function.update_self .., h1⟩]
    exact rt22Sg_congr j _ _ (fun k hk => Function.update_of_ne (ne_of_lt hk) _ _)
  · rw [if_neg h, if_neg]
    rintro ⟨hk, h0, h1⟩
    apply h ⟨h1, ?_⟩
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [h0]
    · rw [Function.update_of_ne hkj]; exact hk k hkj

private lemma rt22f_annH_apply {m : ℕ} (j : Fin m) (n n' : Fock m) :
    (annihilation m j)ᴴ n n' = if n j = 1 ∧ n' = Function.update n j 0 then rt22Sg j n else 0 := by
  rw [Matrix.conjTranspose_apply, rt22f_ann_apply]
  split_ifs <;> simp [rt22Sg_star]

private lemma rt22f_mul_ann {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    (M * annihilation m j) n n'' =
      if n'' j = 1 then M n (Function.update n'' j 0) * rt22Sg j n'' else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rt22f_ann_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n'' j 0)]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    simp [h]

private lemma rt22f_annH_mul {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    ((annihilation m j)ᴴ * M) n n'' =
      if n j = 1 then rt22Sg j n * M (Function.update n j 0) n'' else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rt22f_annH_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n j 0)]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    simp [h]

private lemma rt22f_mul_annH {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    (M * (annihilation m j)ᴴ) n n'' =
      if n'' j = 0 then M n (Function.update n'' j 1) * rt22Sg j (Function.update n'' j 1)
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rt22f_annH_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n'' j 1)]
    · rw [if_pos]
      refine ⟨Function.update_self .., ?_⟩
      rw [Function.update_idem]
      exact (Function.update_eq_self_iff.mpr h.symm).symm
    · intro b _ hb
      rw [if_neg, mul_zero]
      rintro ⟨hb1, hb2⟩
      apply hb
      rw [hb2, Function.update_idem]
      exact (Function.update_eq_self_iff.mpr hb1.symm).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg, mul_zero]
    rintro ⟨_, hb2⟩
    apply h
    rw [hb2, Function.update_self]

/-- `{a_i, a_j} = 0`. -/
private lemma rt22f_car1 {m : ℕ} (i j : Fin m) :
    annihilation m i * annihilation m j + annihilation m j * annihilation m i = 0 := by
  ext n n''
  rw [Matrix.add_apply, rt22f_mul_ann, rt22f_mul_ann, rt22f_ann_apply, rt22f_ann_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
      Function.update_comm (Ne.symm hij)]
    by_cases hi : n'' i = 1 <;> by_cases hj : n'' j = 1 <;>
      by_cases hn : n = Function.update (Function.update n'' i 0) j 0 <;> simp [hi, hj, hn]
    -- remaining: the sign identity
    rcases lt_or_gt_of_ne hij with h | h
    · have e1 := rt22Sg_update_ge j i h.le n'' 0
      have e2 := rt22Sg_update_lt i j h n'' 0
      rw [hi] at e2
      simp at e2
      rw [e1]
      linear_combination (-(rt22Sg i n'')) * e2
    · have e1 := rt22Sg_update_ge i j h.le n'' 0
      have e2 := rt22Sg_update_lt j i h n'' 0
      rw [hj] at e2
      simp at e2
      rw [e1]
      linear_combination (-(rt22Sg j n'')) * e2

/-- `{a_i, a_j†} = δ_ij`. -/
private lemma rt22f_car2 {m : ℕ} (i j : Fin m) :
    annihilation m i * (annihilation m j)ᴴ + (annihilation m j)ᴴ * annihilation m i =
      if i = j then 1 else 0 := by
  ext n n''
  rw [Matrix.add_apply, rt22f_mul_annH, rt22f_annH_mul, rt22f_ann_apply, rt22f_ann_apply]
  have fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Matrix.one_apply, Function.update_idem, Function.update_self]
    simp only [true_and]
    by_cases h0 : n'' i = 0
    · have hu : Function.update n'' i 0 = n'' := Function.update_eq_self_iff.mpr h0.symm
      rw [if_pos h0, hu]
      have h1' : ¬ n'' i = 1 := by rw [h0]; decide
      by_cases hnn : n = n''
      · subst hnn; simp [h1', rt22Sg_sq]
      · simp [hnn, h1']
    · have h1' : n'' i = 1 := by
        rcases fin2 (n'' i) with h | h
        · exact absurd h h0
        · exact h
      rw [if_neg h0, zero_add]
      by_cases hn1 : n i = 1
      · rw [if_pos hn1]
        by_cases hnn : n = n''
        · subst hnn; simp [rt22Sg_sq, hn1]
        · have : ¬ (Function.update n i 0 = Function.update n'' i 0) := by
            intro h; apply hnn; funext k
            by_cases hk : k = i
            · subst hk; rw [hn1, h1']
            · have := congrFun h k
              simpa [Function.update_of_ne hk] using this
          simp [hnn, this]
      · rw [if_neg hn1]
        have hnn : n ≠ n'' := by intro h; subst h; exact hn1 h1'
        simp [hnn]
  · rw [if_neg hij, Matrix.zero_apply, Function.update_of_ne hij]
    by_cases hC : n'' j = 0 ∧ n'' i = 1 ∧ n = Function.update (Function.update n'' j 1) i 0
    · obtain ⟨h0, h1, rfl⟩ := hC
      have hnj : (Function.update (Function.update n'' j 1) i 0) j = 1 := by
        rw [Function.update_of_ne (Ne.symm hij), Function.update_self]
      have hupd : Function.update (Function.update (Function.update n'' j 1) i 0) j 0 =
          Function.update n'' i 0 := by
        funext k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self, Function.update_of_ne (Ne.symm hij), h0]
        · by_cases hki : k = i
          · subst hki
            rw [Function.update_of_ne hkj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hkj, Function.update_of_ne hki, Function.update_of_ne hkj,
              Function.update_of_ne hki]
      rw [if_pos h0, if_pos ⟨h1, rfl⟩, if_pos hnj, if_pos ⟨h1, hupd⟩]
      have ejj : rt22Sg j (Function.update n'' j 1) = rt22Sg j n'' :=
        rt22Sg_update_ge j j le_rfl n'' 1
      rcases lt_or_gt_of_ne hij with h | h
      · have e1 : rt22Sg i (Function.update n'' j 1) = rt22Sg i n'' :=
          rt22Sg_update_ge j i h.le n'' 1
        have e2 := rt22Sg_update_lt i j h (Function.update n'' j 1) 0
        rw [Function.update_of_ne hij, h1] at e2
        simp only [Fin.val_one, Fin.val_zero] at e2
        rw [e1, ejj]
        rw [ejj] at e2
        linear_combination (-(rt22Sg i n'')) * e2
      · have e1 := rt22Sg_update_lt j i h n'' 1
        rw [h0] at e1
        simp only [Fin.val_one, Fin.val_zero] at e1
        have e3 : rt22Sg j (Function.update (Function.update n'' j 1) i 0) =
            rt22Sg j (Function.update n'' j 1) := rt22Sg_update_ge i j h.le _ 0
        rw [e3, ejj]
        linear_combination (rt22Sg j n'') * e1
    · have hA : ∀ (_ : n'' j = 0),
          ¬ (n'' i = 1 ∧ n = Function.update (Function.update n'' j 1) i 0) :=
        fun h0 h => hC ⟨h0, h⟩
      have hB : ∀ (_ : n j = 1),
          ¬ (n'' i = 1 ∧ Function.update n j 0 = Function.update n'' i 0) := by
        rintro hn1 ⟨h1, h⟩
        apply hC
        have h0 : n'' j = 0 := by
          have := congrFun h j
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij)] at this
          exact this.symm
        refine ⟨h0, h1, ?_⟩
        funext k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_of_ne (Ne.symm hij), Function.update_self, hn1]
        · by_cases hki : k = i
          · subst hki
            have := congrFun h k
            rw [Function.update_of_ne hkj, Function.update_self] at this
            rw [Function.update_self, this]
          · have := congrFun h k
            rw [Function.update_of_ne hkj, Function.update_of_ne hki] at this
            rw [Function.update_of_ne hki, Function.update_of_ne hkj, this]
      by_cases h0 : n'' j = 0
      · rw [if_pos h0, if_neg (hA h0), zero_mul, zero_add]
        by_cases hn1 : n j = 1
        · rw [if_pos hn1, if_neg (hB hn1), mul_zero]
        · rw [if_neg hn1]
      · rw [if_neg h0, zero_add]
        by_cases hn1 : n j = 1
        · rw [if_pos hn1, if_neg (hB hn1), mul_zero]
        · rw [if_neg hn1]

private lemma rt22_RP2 (m : ℕ) (K : Finset (Fin m)) :
    regionParity m K * regionParity m K = 1 := by
  rw [regionParity, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext n
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma rt22_RPH (m : ℕ) (K : Finset (Fin m)) :
    (regionParity m K)ᴴ = regionParity m K := by
  rw [regionParity, Matrix.diagonal_conjTranspose]
  congr 1
  funext n
  simp

private lemma rt22_RP_out (m : ℕ) (K : Finset (Fin m)) (j : Fin m) (hj : j ∉ K) :
    regionParity m K * annihilation m j = annihilation m j * regionParity m K := by
  ext n n'
  rw [regionParity, Matrix.diagonal_mul, Matrix.mul_diagonal, rt22f_ann_apply]
  split_ifs with h
  · obtain ⟨_, rfl⟩ := h
    have e : ∑ k ∈ K, ((Function.update n' j 0) k).val = ∑ k ∈ K, (n' k).val :=
      Finset.sum_congr rfl (fun k hk => by
        rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))])
    rw [e, mul_comm]
  · simp

private lemma rt22_RP_in (m : ℕ) (K : Finset (Fin m)) (j : Fin m) (hj : j ∈ K) :
    regionParity m K * annihilation m j = -(annihilation m j * regionParity m K) := by
  ext n n'
  rw [Matrix.neg_apply, regionParity, Matrix.diagonal_mul, Matrix.mul_diagonal, rt22f_ann_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    have e1 := Finset.add_sum_erase K (fun k => ((Function.update n' j 0) k).val) hj
    have e2 := Finset.add_sum_erase K (fun k => (n' k).val) hj
    have e3 : ∑ k ∈ K.erase j, ((Function.update n' j 0) k).val =
        ∑ k ∈ K.erase j, (n' k).val :=
      Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    simp only [Function.update_self] at e1
    rw [h1] at e2
    rw [← e1, ← e2, e3]
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_add, pow_one]
    ring
  · simp

private lemma rt22_RPH_out (m : ℕ) (K : Finset (Fin m)) (j : Fin m) (hj : j ∉ K) :
    regionParity m K * (annihilation m j)ᴴ = (annihilation m j)ᴴ * regionParity m K := by
  have := congrArg Matrix.conjTranspose (rt22_RP_out m K j hj)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rt22_RPH] at this
  exact this.symm

private lemma rt22_RPH_in (m : ℕ) (K : Finset (Fin m)) (j : Fin m) (hj : j ∈ K) :
    regionParity m K * (annihilation m j)ᴴ = -((annihilation m j)ᴴ * regionParity m K) := by
  have := congrArg Matrix.conjTranspose (rt22_RP_in m K j hj)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    rt22_RPH] at this
  rw [this, neg_neg]

/-- Anticommutation of distinct modes, in all four forms. -/
private lemma rt22_anti {m : ℕ} (j k : Fin m) (hjk : j ≠ k) :
    annihilation m j * annihilation m k = -(annihilation m k * annihilation m j) ∧
    annihilation m j * (annihilation m k)ᴴ = -((annihilation m k)ᴴ * annihilation m j) ∧
    (annihilation m j)ᴴ * annihilation m k = -(annihilation m k * (annihilation m j)ᴴ) ∧
    (annihilation m j)ᴴ * (annihilation m k)ᴴ = -((annihilation m k)ᴴ * (annihilation m j)ᴴ) := by
  have c1 := rt22f_car1 j k
  have c2 := rt22f_car2 j k
  have c3 := rt22f_car2 k j
  rw [if_neg hjk] at c2
  rw [if_neg (Ne.symm hjk)] at c3
  have c4 := congrArg Matrix.conjTranspose (rt22f_car1 k j)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero] at c4
  refine ⟨eq_neg_of_add_eq_zero_left c1, eq_neg_of_add_eq_zero_left c2,
    eq_neg_of_add_eq_zero_left ?_, eq_neg_of_add_eq_zero_left c4⟩
  rw [add_comm]
  exact c3

/-- An element commuting with the generators of `A(K)` commutes with all of `A(K)`. -/
private lemma rt22_mem_centralizer {m : ℕ} (K : Finset (Fin m)) (Z : Matrix (Fock m) (Fock m) ℂ)
    (h : ∀ k ∈ K, annihilation m k * Z = Z * annihilation m k ∧
      (annihilation m k)ᴴ * Z = Z * (annihilation m k)ᴴ) :
    Z ∈ Subalgebra.centralizer ℂ (regionalAlg m K : Set (Matrix (Fock m) (Fock m) ℂ)) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  have hle : regionalAlg m K ≤ Subalgebra.centralizer ℂ ({Z} : Set (Matrix (Fock m) (Fock m) ℂ)) := by
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain ⟨k, hk, rfl | rfl⟩ := hx
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact (h k hk).1.symm
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact (h k hk).2.symm
  have := hle hy
  rw [Subalgebra.mem_centralizer_iff] at this
  exact (this Z rfl).symm

private lemma rt22_two_zero {n : Type*} (x : Matrix n n ℂ) (h : -x = x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel x
  ext i j
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  rcases this with h | h
  · norm_num at h
  · simpa using h

/-- Graded commutation of homogeneous elements of disjoint regional CAR algebras. -/
private lemma rt22_gc (m : ℕ) (I K : Finset (Fin m)) (hIK : Disjoint I K) (p q : Fin 2)
    (X Y : Matrix (Fock m) (Fock m) ℂ) (hX : X ∈ homog m I p) (hY : Y ∈ homog m K q) :
    X * Y = ((-1 : ℂ) ^ (p.val * q.val)) • (Y * X) := by
  set P := regionParity m K with hPdef
  set Q := regionParity m I with hQdef
  set C := Subalgebra.centralizer ℂ (regionalAlg m K : Set (Matrix (Fock m) (Fock m) ℂ))
    with hCdef
  have hPP : P * P = 1 := rt22_RP2 m K
  have hQQ : Q * Q = 1 := rt22_RP2 m I
  have hQmul : ∀ a b : Matrix (Fock m) (Fock m) ℂ, Q * (a * b) * Q = (Q * a * Q) * (Q * b * Q) := by
    intro a b
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q (b * Q), hQQ, Matrix.one_mul]
  have hgen : ∀ j ∈ I, ∀ x : Matrix (Fock m) (Fock m) ℂ,
      (x = annihilation m j ∨ x = (annihilation m j)ᴴ) →
      Q * x * Q = -x ∧ x * P ∈ C ∧ x * P = P * x := by
    intro j hj x hx
    have hjK : j ∉ K := Finset.disjoint_left.mp hIK hj
    rcases hx with rfl | rfl
    · refine ⟨?_, ?_, (rt22_RP_out m K j hjK).symm⟩
      · rw [hQdef, rt22_RP_in m I j hj, neg_mul, Matrix.mul_assoc, ← hQdef, hQQ, Matrix.mul_one]
      · apply rt22_mem_centralizer
        intro k hk
        have hjk : j ≠ k := fun e => hjK (e ▸ hk)
        obtain ⟨a1, a2, -, -⟩ := rt22_anti j k hjk
        constructor
        · calc annihilation m k * (annihilation m j * P)
              = annihilation m k * annihilation m j * P := by rw [Matrix.mul_assoc]
            _ = -(annihilation m j * annihilation m k) * P := by rw [a1, neg_neg]
            _ = annihilation m j * (-(annihilation m k * P)) := by
                rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = annihilation m j * P * annihilation m k := by
                rw [hPdef, ← rt22_RP_in m K k hk, Matrix.mul_assoc]
        · calc (annihilation m k)ᴴ * (annihilation m j * P)
              = (annihilation m k)ᴴ * annihilation m j * P := by rw [Matrix.mul_assoc]
            _ = -(annihilation m j * (annihilation m k)ᴴ) * P := by rw [a2, neg_neg]
            _ = annihilation m j * (-((annihilation m k)ᴴ * P)) := by
                rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = annihilation m j * P * (annihilation m k)ᴴ := by
                rw [hPdef, ← rt22_RPH_in m K k hk, Matrix.mul_assoc]
    · refine ⟨?_, ?_, (rt22_RPH_out m K j hjK).symm⟩
      · rw [hQdef, rt22_RPH_in m I j hj, neg_mul, Matrix.mul_assoc, ← hQdef, hQQ, Matrix.mul_one]
      · apply rt22_mem_centralizer
        intro k hk
        have hjk : j ≠ k := fun e => hjK (e ▸ hk)
        obtain ⟨-, -, a3, a4⟩ := rt22_anti j k hjk
        constructor
        · calc annihilation m k * ((annihilation m j)ᴴ * P)
              = annihilation m k * (annihilation m j)ᴴ * P := by rw [Matrix.mul_assoc]
            _ = -((annihilation m j)ᴴ * annihilation m k) * P := by rw [a3, neg_neg]
            _ = (annihilation m j)ᴴ * (-(annihilation m k * P)) := by
                rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = (annihilation m j)ᴴ * P * annihilation m k := by
                rw [hPdef, ← rt22_RP_in m K k hk, Matrix.mul_assoc]
        · calc (annihilation m k)ᴴ * ((annihilation m j)ᴴ * P)
              = (annihilation m k)ᴴ * (annihilation m j)ᴴ * P := by rw [Matrix.mul_assoc]
            _ = -((annihilation m j)ᴴ * (annihilation m k)ᴴ) * P := by rw [a4, neg_neg]
            _ = (annihilation m j)ᴴ * (-((annihilation m k)ᴴ * P)) := by
                rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = (annihilation m j)ᴴ * P * (annihilation m k)ᴴ := by
                rw [hPdef, ← rt22_RPH_in m K k hk, Matrix.mul_assoc]
  have key : ∀ x ∈ regionalAlg m I, ∃ x0 x1 : Matrix (Fock m) (Fock m) ℂ, x = x0 + x1 ∧
      Q * x0 * Q = x0 ∧ Q * x1 * Q = -x1 ∧ x0 ∈ C ∧ x1 * P ∈ C ∧ x0 * P = P * x0 ∧
      x1 * P = P * x1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain ⟨j, hj, hx'⟩ := hx
      obtain ⟨h1, h2, h3⟩ := hgen j hj x hx'
      exact ⟨0, x, by simp, by simp, h1, C.zero_mem, h2, by simp, h3⟩
    | algebraMap r =>
      refine ⟨algebraMap ℂ _ r, 0, by simp, ?_, by simp, C.algebraMap_mem r, by simp [C.zero_mem],
        ?_, by simp⟩
      · rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]
      · rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]
    | add x y _ _ hx hy =>
      obtain ⟨x0, x1, rfl, a1, a2, a3, a4, a5, a6⟩ := hx
      obtain ⟨y0, y1, rfl, b1, b2, b3, b4, b5, b6⟩ := hy
      refine ⟨x0 + y0, x1 + y1, by abel, ?_, ?_, C.add_mem a3 b3, ?_, ?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.add_mul, a1, b1]
      · rw [Matrix.mul_add, Matrix.add_mul, a2, b2, neg_add]
      · rw [Matrix.add_mul]
        exact C.add_mem a4 b4
      · rw [Matrix.add_mul, Matrix.mul_add, a5, b5]
      · rw [Matrix.add_mul, Matrix.mul_add, a6, b6]
    | mul x y _ _ hx hy =>
      obtain ⟨x0, x1, rfl, a1, a2, a3, a4, a5, a6⟩ := hx
      obtain ⟨y0, y1, rfl, b1, b2, b3, b4, b5, b6⟩ := hy
      refine ⟨x0 * y0 + x1 * y1, x0 * y1 + x1 * y0, by noncomm_ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.add_mul, hQmul, hQmul, a1, b1, a2, b2, neg_mul_neg]
      · rw [Matrix.mul_add, Matrix.add_mul, hQmul, hQmul, a1, b1, a2, b2, Matrix.mul_neg,
          neg_mul, neg_add]
      · have e : x1 * y1 = (x1 * P) * (y1 * P) := by
          rw [b6, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
        rw [e]
        exact C.add_mem (C.mul_mem a3 b3) (C.mul_mem a4 b4)
      · have e : (x0 * y1 + x1 * y0) * P = x0 * (y1 * P) + (x1 * P) * y0 := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc x1, b5, ← Matrix.mul_assoc x1]
        rw [e]
        exact C.add_mem (C.mul_mem a3 b4) (C.mul_mem a4 b3)
      · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, b5, ← Matrix.mul_assoc, a5,
          Matrix.mul_assoc, Matrix.mul_assoc x1, b6, ← Matrix.mul_assoc x1, a6, Matrix.mul_assoc]
      · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, b6, ← Matrix.mul_assoc, a5,
          Matrix.mul_assoc, Matrix.mul_assoc x1, b5, ← Matrix.mul_assoc x1, a6, Matrix.mul_assoc]
  obtain ⟨hXalg, hXpar⟩ := hX
  obtain ⟨hYalg, hYpar⟩ := hY
  obtain ⟨x0, x1, rfl, a1, a2, a3, a4, -, -⟩ := key X hXalg
  rw [← hQdef, Matrix.mul_add, Matrix.add_mul, a1, a2] at hXpar
  have hcY : ∀ z ∈ C, z * Y = Y * z := fun z hz =>
    ((Subalgebra.mem_centralizer_iff ℂ).mp hz Y hYalg).symm
  have hPY : P * Y = ((-1 : ℂ) ^ q.val) • (Y * P) := by
    calc P * Y = P * Y * (P * P) := by rw [hPP, Matrix.mul_one]
      _ = (P * Y * P) * P := by simp only [Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ q.val) • (Y * P) := by rw [hPdef, hYpar, Matrix.smul_mul]
  rcases (show p = 0 ∨ p = 1 by fin_cases p <;> simp) with rfl | rfl
  · have hx1 : x1 = 0 := by
      apply rt22_two_zero
      simp only [Fin.val_zero, pow_zero, one_smul] at hXpar
      exact add_left_cancel hXpar
    subst hx1
    simp only [add_zero, Fin.val_zero, zero_mul, pow_zero, one_smul]
    exact hcY x0 a3
  · have hx0 : x0 = 0 := by
      apply rt22_two_zero
      simp only [Fin.val_one, pow_one, neg_smul, one_smul, neg_add] at hXpar
      exact (add_right_cancel hXpar).symm
    subst hx0
    simp only [zero_add, Fin.val_one, one_mul]
    calc x1 * Y = (x1 * P) * (P * Y) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
      _ = ((-1 : ℂ) ^ q.val) • ((x1 * P) * Y * P) := by
          rw [hPY, Matrix.mul_smul, Matrix.mul_assoc (x1 * P)]
      _ = ((-1 : ℂ) ^ q.val) • (Y * (x1 * P) * P) := by rw [hcY _ a4]
      _ = ((-1 : ℂ) ^ q.val) • (Y * x1) := by
          rw [Matrix.mul_assoc Y, Matrix.mul_assoc x1, hPP, Matrix.mul_one]

private lemma rt22_graded (m : ℕ) : ∀ (I K : Finset (Fin m)), Disjoint I K → ∀ (p q : Fin 2)
    (X Y : Matrix (Fock m) (Fock m) ℂ), X ∈ homog m I p → Y ∈ homog m K q →
      RealQT.stdMap X * RealQT.stdMap Y =
        (-1 : ℝ) ^ (p.val * q.val) • (RealQT.stdMap Y * RealQT.stdMap X) := by
  intro I K hIK p q X Y hX hY
  rw [← rt22_mul, ← rt22_mul, rt22_gc m I K hIK p q X Y hX hY, ← rt22_smul]
  congr 1
  push_cast
  rfl

theorem solution (m ℓ : ℕ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StFIT m) (SFITR m) ∧
      Set.BijOn RealQT.stdMap (EffFIT m) (EFITR m) ∧
      (∀ Φ ∈ ChanFIT m ℓ, ∃ Φt ∈ CFITR m ℓ, Realifies Φt Φ) ∧
      (∀ Φt ∈ CFITR m ℓ, IsJLinear Φt →
        ∃! Φ : Matrix (Fock m) (Fock m) ℂ → Matrix (Fock ℓ) (Fock ℓ) ℂ,
          Φ ∈ ChanFIT m ℓ ∧ Realifies Φt Φ) ∧
      (∀ ρ ∈ StFIT m, ∀ E ∈ EffFIT m,
        (ρ * E).trace.re = ((1 / 2 : ℝ) • RealQT.stdMap ρ * RealQT.stdMap E).trace) ∧
      (∀ ρ ∈ StFIT m, ∀ E ∈ EffFIT ℓ, ∀ Φ ∈ ChanFIT m ℓ, ∀ Φt ∈ CFITR m ℓ,
        Realifies Φt Φ →
          (E * Φ ρ).trace.re = (RealQT.stdMap E * Φt ((1 / 2 : ℝ) • RealQT.stdMap ρ)).trace) ∧
      ∀ (I K : Finset (Fin m)), Disjoint I K → ∀ (p q : Fin 2)
        (X Y : Matrix (Fock m) (Fock m) ℂ), X ∈ homog m I p → Y ∈ homog m K q →
          RealQT.stdMap X * RealQT.stdMap Y =
            (-1 : ℝ) ^ (p.val * q.val) • (RealQT.stdMap Y * RealQT.stdMap X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := theorem_17 (rt22U m) (rt22U ℓ)
  rw [rt22_SR, ← rt22_St] at h1
  rw [rt22_ER, ← rt22_Eff] at h2
  rw [rt22_CR, ← rt22_Chan] at h3 h4
  rw [← rt22_St, ← rt22_Eff] at h5
  rw [← rt22_St, ← rt22_Eff, rt22_CR, ← rt22_Chan] at h6
  exact ⟨h1, h2, h3, h4, h5, h6, rt22_graded m⟩
