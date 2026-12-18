-- Prove2me | solution 1 for OracleDistill.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:13:56.017038+00:00
-- url     : https://prove2.me/submissions/369fb3fe-a06a-4488-ad88-765ea3e41ad1

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L3K

variable {a b c d ι κ : Type}

theorem krausMap_apply [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem conjChan_apply [Fintype a] (V : Matrix b a ℂ) (X : Matrix a a ℂ) :
    conjChan V X = V * X * Vᴴ := rfl

theorem conjChan_eq_krausMap [Fintype a] (V : Matrix b a ℂ) :
    conjChan V = krausMap (fun _ : Unit => V) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

theorem krausMap_comp [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) :
    krausMap A ∘ₗ krausMap B = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_comp_conjChan [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) :
    krausMap A ∘ₗ conjChan V = krausMap (fun i => A i * V) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem conjChan_comp_krausMap [Fintype a] [Fintype b] [Fintype ι]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) :
    conjChan V ∘ₗ krausMap A = krausMap (fun i => V * A i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

theorem krausMap_equiv [Fintype a] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (K : κ → Matrix b a ℂ) :
    krausMap (fun i => K (e i)) = krausMap K := by
  apply LinearMap.ext; intro X
  simp only [krausMap_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- permutation matrix of an equivalence -/
noncomputable def permMat (e : a ≃ b) : Matrix b a ℂ := Matrix.of fun y x => if y = e x then 1 else 0

theorem sum_ite_equiv [Fintype a] (e : a ≃ b) (y : b) (f : a → ℂ) :
    (∑ x, if y = e x then f x else 0) = f (e.symm y) := by
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [if_neg]; rintro rfl; simp at hx
  · simp

theorem permMat_mul_apply [Fintype a] (e : a ≃ b) (X : Matrix a c ℂ) (y : b) (z : c) :
    (permMat e * X) y z = X (e.symm y) z := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  exact sum_ite_equiv e y (fun x => X x z)

theorem mul_permMat_conjTranspose_apply [Fintype a] (e : a ≃ b) (X : Matrix c a ℂ) (z : c) (y : b) :
    (X * (permMat e)ᴴ) z y = X z (e.symm y) := by
  simp only [Matrix.mul_apply, permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : ∀ x, X z x * star (if y = e x then (1 : ℂ) else 0) = if y = e x then X z x else 0 := by
    intro x; split_ifs <;> simp
  simp only [this]
  exact sum_ite_equiv e y (fun x => X z x)

theorem mul_permMat_apply [Fintype a] [Fintype b] (e : a ≃ b) (X : Matrix c b ℂ) (z : c) (x : a) :
    (X * permMat e) z x = X z (e x) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem reindexChan_eq [Fintype a] [Fintype b] (e : a ≃ b) : reindexChan e = conjChan (permMat e) := by
  apply LinearMap.ext; intro X
  ext y y'
  rw [conjChan_apply, mul_permMat_conjTranspose_apply, permMat_mul_apply]
  rfl

theorem krausMap_single_apply [Fintype a] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ) (x y : a) (i j : b) :
    krausMap K (Matrix.single x y 1) i j = ∑ p, K p i x * star (K p j y) := by
  simp only [krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u _ hu
    rw [Finset.sum_eq_zero]; · simp
    intro v _; simp [Ne.symm hu]
  · simp

theorem superop_ext [Fintype a] [DecidableEq a] {Φ Ψ : Superop a b}
    (h : ∀ u v : a, Φ (Matrix.single u v 1) = Ψ (Matrix.single u v 1)) : Φ = Ψ := by
  apply LinearMap.ext; intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq]
  | h_std_basis i j x =>
    have : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]

theorem tensorMap_single_apply [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (u v : a × c) (i j : b × d) :
    tensorMap Φ Ψ (Matrix.single u v 1) i j =
      Φ (Matrix.single u.1 v.1 1) i.1 j.1 * Ψ (Matrix.single u.2 v.2 1) i.2 j.2 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1, Finset.sum_eq_single u.2,
    Finset.sum_eq_single v.2]
  · simp
  all_goals first
    | (intro x _ hx; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        apply Finset.sum_eq_zero; intro w _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | simp

theorem piMap_single_apply {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) (u v : ι → α) (y₁ y₂ : ι → β) :
    piMap Φ (Matrix.single u v 1) y₁ y₂ = ∏ i, Φ i (Matrix.single (u i) (v i) 1) (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Ne.symm hx]
  · simp

theorem tensorMap_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    [Fintype κ] (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) :
    tensorMap (krausMap A) (krausMap B) = krausMap (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  apply superop_ext; intro u v
  ext i j
  rw [tensorMap_single_apply, krausMap_single_apply, krausMap_single_apply, krausMap_single_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, star_mul']
  ring

theorem piMap_krausMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) :
    piMap (fun i => krausMap (K i)) =
      krausMap (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply, krausMap_single_apply]
  simp only [krausMap_single_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem idS_eq_krausMap [Fintype a] [DecidableEq a] :
    idS a = krausMap (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  apply LinearMap.ext; intro X; simp [krausMap_apply]

theorem tensorMap_id_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (B : ι → Matrix d c ℂ) :
    tensorMap (idS a) (krausMap B) = krausMap (fun i => (1 : Matrix a a ℂ) ⊗ₖ B i) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.punitProd ι).symm (fun p : Unit × ι => (1 : Matrix a a ℂ) ⊗ₖ B p.2)).symm

theorem tensorMap_krausMap_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (A : ι → Matrix b a ℂ) :
    tensorMap (krausMap A) (idS c) = krausMap (fun i => A i ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.prodPUnit ι).symm (fun p : ι × Unit => A p.1 ⊗ₖ (1 : Matrix c c ℂ))).symm

theorem krausMap_unique [Fintype a] [Fintype ι] [Unique ι] (K : ι → Matrix b a ℂ) :
    krausMap K = conjChan (K default) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]


end L3K

namespace TN

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

lemma ip_smul_left (c : ℂ) (x y : α → ℂ) : ip (c • x) y = star c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp [star_mul]; ring

lemma ip_smul_right (c : ℂ) (x y : α → ℂ) : ip x (c • y) = c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma ip_sub_right (x y z : α → ℂ) : ip x (y - z) = ip x y - ip x z := by
  unfold ip; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma nsq_add (x y : α → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (ip x y).re := by
  unfold nsq ip
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, norm_add_sq']

lemma nsq_sub_le (a b : α → ℂ) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  have h1 := norm_sub_le (a i) (b i)
  have h2 : 0 ≤ ‖a i - b i‖ := norm_nonneg _
  nlinarith [norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

/-- `P` acts as an orthogonal projection: `P x ⊥ (1 - P) y`. -/
def OrthP (P : Matrix α α ℂ) : Prop := ∀ x y : α → ℂ, (ip (P *ᵥ x) (y - P *ᵥ y)).re = 0

lemma pyth {P : Matrix α α ℂ} (hP : OrthP P) (x : α → ℂ) :
    nsq x = nsq (P *ᵥ x) + nsq (x - P *ᵥ x) := by
  have e : x = P *ᵥ x + (x - P *ᵥ x) := by abel
  conv_lhs => rw [e]
  rw [nsq_add, hP x x]; ring

lemma orth_swap {P : Matrix α α ℂ} (hP : OrthP P) (x y : α → ℂ) :
    (ip (x - P *ᵥ x) (P *ᵥ y)).re = 0 := by
  rw [ip_conj, Complex.star_def, Complex.conj_re]
  exact hP y x

/-- Gao's quantum union bound, in the sharp form with the error term `2‖v - u_m‖²`. -/
lemma gao (P : ℕ → Matrix α α ℂ) (hP : ∀ t, OrthP (P t)) (v : α → ℂ) (u : ℕ → α → ℂ)
    (hu0 : u 0 = v) (hu : ∀ t, u (t + 1) = P t *ᵥ u t) (m : ℕ) :
    nsq v - nsq (u m) + 2 * nsq (v - u m) ≤
      4 * ∑ t ∈ Finset.range m, nsq (v - P t *ᵥ v) := by
  induction m with
  | zero => simp [hu0, nsq_zero]
  | succ m ih =>
    set w := v - u m with hw
    have h1 : nsq (u m) = nsq (u (m + 1)) + nsq (u m - P m *ᵥ u m) := by
      rw [hu]; exact pyth (hP m) (u m)
    have h2 : v - u (m + 1) = (v - P m *ᵥ v) + P m *ᵥ w := by
      rw [hu, hw, Matrix.mulVec_sub]; abel
    have h3 : nsq (v - u (m + 1)) = nsq (v - P m *ᵥ v) + nsq (P m *ᵥ w) := by
      rw [h2, nsq_add, orth_swap (hP m) v w]; ring
    have h4 : nsq w = nsq (P m *ᵥ w) + nsq (w - P m *ᵥ w) := pyth (hP m) w
    have h5 : u m - P m *ᵥ u m = (v - P m *ᵥ v) - (w - P m *ᵥ w) := by
      rw [hw, Matrix.mulVec_sub]; abel
    have h6 : nsq (u m - P m *ᵥ u m) ≤ 2 * nsq (v - P m *ᵥ v) + 2 * nsq (w - P m *ᵥ w) := by
      rw [h5]; exact nsq_sub_le _ _
    rw [Finset.sum_range_succ]
    linarith

lemma proj_mulVec (φ x : α → ℂ) : proj φ *ᵥ x = (ip φ x) • φ := by
  funext i
  simp only [proj, Matrix.mulVec, dotProduct, ip, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma orth_proj {φ : α → ℂ} (hφ : nsq φ = 1) : OrthP (proj φ) := by
  intro x y
  rw [proj_mulVec, proj_mulVec, ip_smul_left, ip_sub_right, ip_smul_right, ip_self, hφ]
  simp

lemma orth_one_sub [DecidableEq α] {P : Matrix α α ℂ} (hP : OrthP P) : OrthP (1 - P) := by
  intro x y
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have : y - (y - P *ᵥ y) = P *ᵥ y := by abel
  rw [this]
  exact orth_swap hP x y


end TN

namespace TN

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The trace norm of a Hermitian matrix is the sum of the absolute eigenvalues. -/
lemma traceNorm_herm (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hY.eigenvalues i| := by
  set hB := (posSemidef_conjTranspose_mul_self Y).isHermitian with hBdef
  have hYY : Yᴴ * Y = cfc (fun x : ℝ => x ^ 2) Y := by
    rw [hY.eq]
    rw [cfc_pow (fun x : ℝ => x) 2 Y (ha := hY.isSelfAdjoint), cfc_id' ℝ Y (ha := hY.isSelfAdjoint),
      pow_two]
  have h1 : (Yᴴ * Y).charpoly.roots =
      Multiset.map (fun i => (((hY.eigenvalues i) ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hYY, hY.charpoly_cfc_eq, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [h1] at h2
  have h3 : Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun i => (hY.eigenvalues i) ^ 2) Finset.univ.val := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h2.symm
  have h5 : traceNorm Y = ∑ i, Real.sqrt (hB.eigenvalues i) := rfl
  rw [h5]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h4 : Multiset.map (fun i => Real.sqrt (hB.eigenvalues i)) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [h4, h3, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  simp [Real.sqrt_sq_eq_abs]

/-- A matrix of numerical radius at most one (real part). -/
def Contr (M : Matrix S S ℂ) : Prop := ∀ v : S → ℂ, |(ip v (M *ᵥ v)).re| ≤ nsq v

lemma ip_adj' (A : Matrix S S ℂ) (v w : S → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma spec (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    Y = (hY.eigenvectorUnitary : Matrix S S ℂ) * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) *
      star (hY.eigenvectorUnitary : Matrix S S ℂ) := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma unit_star_mul (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    star (hY.eigenvectorUnitary : Matrix S S ℂ) * (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2

lemma unit_mul_star (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    (hY.eigenvectorUnitary : Matrix S S ℂ) * star (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2

/-- Hölder-type bound: `|Re tr(M Y)| ≤ ‖Y‖₁` for a contraction `M`. -/
lemma re_trace_le (Y : Matrix S S ℂ) (hY : Y.IsHermitian) (M : Matrix S S ℂ) (hM : Contr M) :
    |(M * Y).trace.re| ≤ traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  rw [← hU] at hUU
  have hYs := spec Y hY
  rw [← hU] at hYs
  have htr : (M * Y).trace = ∑ i, ip (fun a => U a i) (M *ᵥ fun a => U a i) *
      ((hY.eigenvalues i : ℝ) : ℂ) := by
    nth_rewrite 1 [hYs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    congr 1
  have hcol : ∀ i, nsq (fun a => U a i) = 1 := by
    intro i
    have h := congrFun (congrFun hUU i) i
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    have h2 : ip (fun a => U a i) (fun a => U a i) = 1 := by
      unfold ip; rw [← h]
    rw [ip_self] at h2
    exact_mod_cast h2
  rw [htr, traceNorm_herm Y hY, Complex.re_sum]
  calc |∑ i, (ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re|
      ≤ ∑ i, |(ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |hY.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
        have := hM (fun a => U a i)
        rw [hcol i] at this
        nlinarith [abs_nonneg (hY.eigenvalues i)]

/-- The sign of a Hermitian matrix attains the trace norm. -/
lemma exists_sign (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    ∃ M : Matrix S S ℂ, Contr M ∧ (M * Y).trace.re = traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  have hUU' := unit_mul_star Y hY
  rw [← hU] at hUU hUU'
  have hYs := spec Y hY
  rw [← hU] at hYs
  let sg : S → ℂ := fun i => if 0 ≤ hY.eigenvalues i then 1 else -1
  refine ⟨U * diagonal sg * star U, ?_, ?_⟩
  · intro v
    have h1 : ip v ((U * diagonal sg * star U) *ᵥ v) =
        ip (star U *ᵥ v) (diagonal sg *ᵥ (star U *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have key := ip_adj' (Uᴴ) v (diagonal sg *ᵥ (star U *ᵥ v))
      rw [Matrix.conjTranspose_conjTranspose] at key
      rw [← key]
      rfl
    rw [h1]
    set w := star U *ᵥ v with hw
    have h2 : nsq w = nsq v := by
      have := ip_adj' (star U) v w
      have h3 : ip w w = ip v v := by
        rw [hw, ip_adj', Matrix.mulVec_mulVec]
        rw [show (star U)ᴴ = U by rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]]
        rw [hUU', Matrix.one_mulVec]
      rw [ip_self, ip_self] at h3
      exact_mod_cast h3
    rw [← h2]
    unfold ip nsq
    rw [Complex.re_sum]
    calc |∑ i, (star (w i) * (diagonal sg *ᵥ w) i).re|
        ≤ ∑ i, |(star (w i) * (diagonal sg *ᵥ w) i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖w i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Matrix.mulVec_diagonal]
          have hn : (star (w i) * (sg i * w i)) = sg i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
            push_cast; ring
          rw [hn]
          simp only [sg]
          have hx : (0 : ℝ) ≤ ‖w i‖ ^ 2 := by positivity
          split_ifs
          · rw [one_mul, Complex.ofReal_re, abs_of_nonneg hx]
          · rw [neg_one_mul, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hx]
  · have htr : (U * diagonal sg * star U * Y).trace =
        ∑ i, sg i * ((hY.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [hYs]
      have : U * diagonal sg * star U * (U * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * star U) =
          U * (diagonal sg * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [htr, traceNorm_herm Y hY, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push_neg at h; simp [abs_of_neg h]

lemma tn_nonneg {β : Type} [Fintype β] [DecidableEq β] (Y : Matrix β β ℂ) : 0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma tn_sub (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y - Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y - Z) (hY.sub hZ)
  rw [← hMe, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := neg_abs_le ((M * Z).trace.re)
  linarith

lemma tn_add (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y + Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y + Z) (hY.add hZ)
  rw [← hMe, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := le_abs_self ((M * Z).trace.re)
  linarith

lemma herm_kraus {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (Y : Matrix S S ℂ)
    (hY : Y.IsHermitian) : (krausMap K Y).IsHermitian := by
  simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.eq,
    Matrix.mul_assoc]

lemma ip_sum_right' {ι : Type} [Fintype ι] (v : S → ℂ) (w : ι → S → ℂ) :
    ∑ i, ip v (w i) = ip v (∑ i, w i) := by
  unfold ip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_apply, Finset.mul_sum]

lemma kraus_complete {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (v : S → ℂ) : ∑ i, nsq (K i *ᵥ v) = nsq v := by
  have h2 : ((∑ i, nsq (K i *ᵥ v) : ℝ) : ℂ) = ((nsq v : ℝ) : ℂ) := by
    push_cast
    simp_rw [← ip_self, ip_adj', Matrix.mulVec_mulVec]
    rw [ip_sum_right' v (fun i => ((K i)ᴴ * K i) *ᵥ v), ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  exact_mod_cast h2

/-- Kraus channels contract the trace norm of Hermitian matrices. -/
lemma tn_kraus {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (Y : Matrix S S ℂ) (hY : Y.IsHermitian) : traceNorm (krausMap K Y) ≤ traceNorm Y := by
  obtain ⟨M, hM, hMe⟩ := exists_sign _ (herm_kraus K Y hY)
  have htr : (M * krausMap K Y).trace = ((∑ i, (K i)ᴴ * M * K i) * Y).trace := by
    simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hC : Contr (∑ i, (K i)ᴴ * M * K i) := by
    intro v
    have e1 : ip v ((∑ i, (K i)ᴴ * M * K i) *ᵥ v) = ∑ i, ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v)) := by
      rw [Matrix.sum_mulVec, ← ip_sum_right']
      apply Finset.sum_congr rfl; intro i _
      rw [ip_adj', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, Complex.re_sum, ← kraus_complete K hK v]
    calc |∑ i, (ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re|
        ≤ ∑ i, |(ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, nsq (K i *ᵥ v) := Finset.sum_le_sum fun i _ => hM _
  rw [← hMe, htr]
  exact le_trans (le_abs_self _) (re_trace_le Y hY _ hC)

end TN

namespace TN

lemma density_kraus {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] (K : ι → Matrix β β ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Matrix β β ℂ) (hρ : IsDensity ρ) :
    IsDensity (krausMap K ρ) := by
  constructor
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (K i))
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
    have : ∀ i, (K i * ρ * (K i)ᴴ).trace = ((K i)ᴴ * K i * ρ).trace := by
      intro i
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this, ← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]
    exact hρ.2

lemma tn_density {β : Type} [Fintype β] [DecidableEq β] (ρ : Matrix β β ℂ) (hρ : IsDensity ρ) :
    traceNorm ρ = 1 := by
  obtain ⟨hpsd, htr⟩ := hρ
  have h := traceNorm_herm ρ hpsd.1
  rw [h]
  simp_rw [abs_of_nonneg (hpsd.eigenvalues_nonneg _)]
  have h2 := hpsd.1.trace_eq_sum_eigenvalues
  have h3 : ((∑ i, hpsd.1.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; exact h2.symm.trans htr
  exact_mod_cast h3

lemma kron_complete {β γ ι : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype ι] (K : ι → Matrix β β ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (K i ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix γ γ ℂ)) = 1 := by
  have : ∀ i, (K i ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ((K i)ᴴ * K i) ⊗ₖ (1 : Matrix γ γ ℂ) := by
    intro i
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [this]
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hK]
  by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [Matrix.one_apply, hab, hcd]

lemma density_tensor {β : Type} [Fintype β] [DecidableEq β] (Λ : Superop β β) (hΛ : IsChannel Λ)
    (k : ℕ) (ρ : Matrix (β × Fin k) (β × Fin k) ℂ) (hρ : IsDensity ρ) :
    IsDensity (tensorMap Λ (idS (Fin k)) ρ) := by
  obtain ⟨n, K, hK, rfl⟩ := hΛ
  rw [L3K.tensorMap_krausMap_id]
  exact density_kraus _ (kron_complete K hK) ρ hρ

lemma herm_density {β : Type} [Fintype β] {ρ : Matrix β β ℂ} (hρ : IsDensity ρ) :
    ρ.IsHermitian := hρ.1.isHermitian

end TN

namespace TN

variable {β : Type} [Fintype β] [DecidableEq β]

lemma chan_density (Φ : Superop β β) (hΦ : IsChannel Φ) (ρ : Matrix β β ℂ) (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  exact density_kraus K hK ρ hρ

lemma chan_herm (Φ : Superop β β) (hΦ : IsChannel Φ) (Y : Matrix β β ℂ) (hY : Y.IsHermitian) :
    (Φ Y).IsHermitian := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  exact herm_kraus K Y hY

lemma chan_tn (Φ : Superop β β) (hΦ : IsChannel Φ) (Y : Matrix β β ℂ) (hY : Y.IsHermitian) :
    traceNorm (Φ Y) ≤ traceNorm Y := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  exact tn_kraus K hK Y hY

lemma idS_channel : IsChannel (idS β) := by
  refine ⟨1, fun _ => 1, by simp, ?_⟩
  apply LinearMap.ext; intro X
  simp [krausMap, idS]

lemma tensor_sub (Λ₁ Λ₂ : Superop β β) (k : ℕ) (ρ : Matrix (β × Fin k) (β × Fin k) ℂ) :
    tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ =
      tensorMap Λ₁ (idS (Fin k)) ρ - tensorMap Λ₂ (idS (Fin k)) ρ := by
  ext i j
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.sub_apply,
    LinearMap.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma dnorm_bdd (Λ₁ Λ₂ : Superop β β) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    BddAbove {t : ℝ | ∃ (k : ℕ) (ρ : Matrix (β × Fin k) (β × Fin k) ℂ), IsDensity ρ ∧
      t = traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ)} := by
  refine ⟨2, ?_⟩
  rintro t ⟨k, ρ, hρ, rfl⟩
  rw [tensor_sub]
  have dA := density_tensor Λ₁ h1 k ρ hρ
  have dB := density_tensor Λ₂ h2 k ρ hρ
  have := tn_sub _ _ (herm_density dA) (herm_density dB)
  rw [tn_density _ dA, tn_density _ dB] at this
  linarith

lemma expand_apply (Φ : Superop β β) (σ : Matrix β β ℂ) (i j : β) :
    Φ σ i j = ∑ a₁, ∑ a₂, σ a₁ a₂ * Φ (single a₁ a₂ 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₂ _
  have : single a₁ a₂ (σ a₁ a₂) = σ a₁ a₂ • single a₁ a₂ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- A difference of channels on a single input is bounded by its diamond norm. -/
lemma dnorm_ge (Λ₁ Λ₂ : Superop β β) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂)
    (σ : Matrix β β ℂ) (hσ : IsDensity σ) :
    traceNorm ((Λ₁ - Λ₂) σ) ≤ dnorm (Λ₁ - Λ₂) := by
  let e : β × Fin 1 ≃ β := Equiv.prodUnique β (Fin 1)
  let ρ' : Matrix (β × Fin 1) (β × Fin 1) ℂ := σ.submatrix e e
  have hρ' : IsDensity ρ' := by
    refine ⟨hσ.1.submatrix e, ?_⟩
    have : ρ'.trace = σ.trace := by
      simp only [ρ', Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun b => σ b b)
    rw [this]; exact hσ.2
  have hT : tensorMap (Λ₁ - Λ₂) (idS (Fin 1)) ρ' = ((Λ₁ - Λ₂) σ).submatrix e e := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    obtain rfl : i' = 0 := Subsingleton.elim _ _
    obtain rfl : j' = 0 := Subsingleton.elim _ _
    simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.submatrix_apply]
    rw [expand_apply (Λ₁ - Λ₂) σ]
    simp only [Fin.sum_univ_one, ρ', Matrix.submatrix_apply, idS, LinearMap.id_apply,
      Matrix.single_apply_same, mul_one]
    rfl
  have hH : ((Λ₁ - Λ₂) σ).IsHermitian := by
    rw [LinearMap.sub_apply]
    exact (herm_density (chan_density Λ₁ h1 σ hσ)).sub (herm_density (chan_density Λ₂ h2 σ hσ))
  have key : traceNorm ((Λ₁ - Λ₂) σ) ≤ traceNorm (((Λ₁ - Λ₂) σ).submatrix e e) := by
    obtain ⟨M, hM, hMe⟩ := exists_sign _ hH
    have hM' : Contr (M.submatrix e e) := by
      intro v
      set w : β → ℂ := fun b => v (e.symm b) with hw
      have e1 : ip v (M.submatrix e e *ᵥ v) = ip w (M *ᵥ w) := by
        unfold ip
        rw [← Equiv.sum_comp e.symm]
        apply Finset.sum_congr rfl; intro b _
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply, hw]
        congr 1
        rw [← Equiv.sum_comp e.symm]
        simp
      have e2 : nsq v = nsq w := by
        unfold nsq
        rw [← Equiv.sum_comp e.symm]
      rw [e1, e2]; exact hM w
    have htr : (M.submatrix e e * ((Λ₁ - Λ₂) σ).submatrix e e).trace = (M * (Λ₁ - Λ₂) σ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro b _
      rw [← Equiv.sum_comp e.symm]
      simp
    rw [← hMe, ← htr]
    exact le_trans (le_abs_self _) (re_trace_le _ (hH.submatrix e) _ hM')
  calc traceNorm ((Λ₁ - Λ₂) σ) ≤ traceNorm (((Λ₁ - Λ₂) σ).submatrix e e) := key
    _ = traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin 1)) ρ') := by rw [hT]
    _ ≤ dnorm (Λ₁ - Λ₂) := le_csSup (dnorm_bdd Λ₁ Λ₂ h1 h2) ⟨1, ρ', hρ', rfl⟩

lemma tn_zero : traceNorm (0 : Matrix β β ℂ) = 0 := by
  rw [traceNorm_herm 0 Matrix.isHermitian_zero]
  have : (Matrix.isHermitian_zero : (0 : Matrix β β ℂ).IsHermitian).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).mpr rfl
  simp [this]

end TN

/-- **Lemma 3** (Hybrid argument; arXiv:2609.31596v1, Lemma 3, p. 30). Consider a process that
prepares a state `ρ` and then applies channels `V₀, Λ₁, V₁, …, Λ_T, V_T` in sequence. If each `Λ_t`
is replaced by a channel `Λ'_t` with `‖Λ_t − Λ'_t‖⋄ ≤ ϵ_t`, then the final state changes by at most
`∑_{t=1}^T ϵ_t` in trace norm, and the outcome distribution of any measurement of the final state
changes by at most `∑_{t=1}^T ϵ_t` in total variation distance.

The channels act on one finite space `S`; `Λ`, `Λ'`, `ϵ` are indexed by `Fin T` (`t = 1, …, T`
shifted to `0, …, T-1`); a measurement is a POVM `{M_y}` and the total variation distance is
`(1/2) ∑_y |tr(M_y ρ_T) − tr(M_y ρ'_T)|`. -/
theorem solution {S : Type} [Fintype S] [DecidableEq S] {T : ℕ} (V : Fin (T + 1) → Superop S S)
    (Λ Λ' : Fin T → Superop S S) (ϵ : Fin T → ℝ) (ρ : Matrix S S ℂ)
    (hV : ∀ t, IsChannel (V t)) (hΛ : ∀ t, IsChannel (Λ t)) (hΛ' : ∀ t, IsChannel (Λ' t))
    (hρ : IsDensity ρ) (hϵ : ∀ t, dnorm (Λ t - Λ' t) ≤ ϵ t) :
    traceNorm (chainChan V Λ ρ - chainChan V Λ' ρ) ≤ ∑ t, ϵ t ∧
      ∀ (Y : Type) [Fintype Y] (M : Y → Matrix S S ℂ), (∀ y, (M y).PosSemidef) → ∑ y, M y = 1 →
        (1 / 2) * ∑ y, |(M y * chainChan V Λ ρ).trace.re - (M y * chainChan V Λ' ρ).trace.re|
          ≤ ∑ t, ϵ t := by
  -- the channels applied at each step
  have hVc : ∀ t : ℕ, IsChannel (if h : t < T + 1 then V ⟨t, h⟩ else idS S) := by
    intro t; split_ifs
    · exact hV _
    · exact TN.idS_channel
  have hLc : ∀ (L : Fin T → Superop S S), (∀ t, IsChannel (L t)) →
      ∀ t : ℕ, IsChannel (if h : t < T then L ⟨t, h⟩ else idS S) := by
    intro L hL t; split_ifs
    · exact hL _
    · exact TN.idS_channel
  -- every intermediate state is a density
  have hdens : ∀ (L : Fin T → Superop S S), (∀ t, IsChannel (L t)) →
      ∀ t : ℕ, IsDensity (chainAux V L t ρ) := by
    intro L hL t
    induction t with
    | zero => exact TN.chan_density _ (hV _) ρ hρ
    | succ t ih =>
      show IsDensity (((if h : t + 1 < T + 1 then V ⟨t + 1, h⟩ else idS S) ∘ₗ
        (if h : t < T then L ⟨t, h⟩ else idS S) ∘ₗ chainAux V L t) ρ)
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      exact TN.chan_density _ (hVc (t + 1)) _ (TN.chan_density _ (hLc L hL t) _ ih)
  -- the hybrid argument
  have hmain : ∀ t : ℕ, t ≤ T → traceNorm (chainAux V Λ t ρ - chainAux V Λ' t ρ) ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t), ϵ s := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [chainAux, sub_self, TN.tn_zero]
      simp
    | succ t ih =>
      intro ht
      have htT : t < T := by omega
      have hA := hdens Λ hΛ t
      have hA' := hdens Λ' hΛ' t
      have e1 : chainAux V Λ (t + 1) ρ = V ⟨t + 1, by omega⟩ (Λ ⟨t, htT⟩ (chainAux V Λ t ρ)) := by
        show ((if h : t + 1 < T + 1 then V ⟨t + 1, h⟩ else idS S) ∘ₗ
          (if h : t < T then Λ ⟨t, h⟩ else idS S) ∘ₗ chainAux V Λ t) ρ = _
        rw [dif_pos (by omega : t + 1 < T + 1), dif_pos htT]; rfl
      have e2 : chainAux V Λ' (t + 1) ρ =
          V ⟨t + 1, by omega⟩ (Λ' ⟨t, htT⟩ (chainAux V Λ' t ρ)) := by
        show ((if h : t + 1 < T + 1 then V ⟨t + 1, h⟩ else idS S) ∘ₗ
          (if h : t < T then Λ' ⟨t, h⟩ else idS S) ∘ₗ chainAux V Λ' t) ρ = _
        rw [dif_pos (by omega : t + 1 < T + 1), dif_pos htT]; rfl
      rw [e1, e2, ← map_sub]
      set A := chainAux V Λ t ρ
      set A' := chainAux V Λ' t ρ
      have hd1 : Λ ⟨t, htT⟩ A - Λ' ⟨t, htT⟩ A' =
          Λ ⟨t, htT⟩ (A - A') + (Λ ⟨t, htT⟩ - Λ' ⟨t, htT⟩) A' := by
        rw [map_sub, LinearMap.sub_apply]; abel
      have hHA : (A - A').IsHermitian := (TN.herm_density hA).sub (TN.herm_density hA')
      have hH1 : (Λ ⟨t, htT⟩ (A - A')).IsHermitian := TN.chan_herm _ (hΛ _) _ hHA
      have hH2 : ((Λ ⟨t, htT⟩ - Λ' ⟨t, htT⟩) A').IsHermitian := by
        rw [LinearMap.sub_apply]
        exact (TN.chan_herm _ (hΛ _) _ (TN.herm_density hA')).sub
          (TN.chan_herm _ (hΛ' _) _ (TN.herm_density hA'))
      have hHs : (Λ ⟨t, htT⟩ A - Λ' ⟨t, htT⟩ A').IsHermitian :=
        (TN.chan_herm _ (hΛ _) _ (TN.herm_density hA)).sub
          (TN.chan_herm _ (hΛ' _) _ (TN.herm_density hA'))
      have hfil : Finset.univ.filter (fun s : Fin T => s.val < t + 1) =
          insert ⟨t, htT⟩ (Finset.univ.filter (fun s : Fin T => s.val < t)) := by
        ext s; simp [Fin.ext_iff]; omega
      have hnot : (⟨t, htT⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T => s.val < t) := by simp
      rw [hfil, Finset.sum_insert hnot]
      calc traceNorm (V ⟨t + 1, by omega⟩ (Λ ⟨t, htT⟩ A - Λ' ⟨t, htT⟩ A'))
          ≤ traceNorm (Λ ⟨t, htT⟩ A - Λ' ⟨t, htT⟩ A') := TN.chan_tn _ (hV _) _ hHs
        _ = traceNorm (Λ ⟨t, htT⟩ (A - A') + (Λ ⟨t, htT⟩ - Λ' ⟨t, htT⟩) A') := by rw [hd1]
        _ ≤ traceNorm (Λ ⟨t, htT⟩ (A - A')) + traceNorm ((Λ ⟨t, htT⟩ - Λ' ⟨t, htT⟩) A') :=
            TN.tn_add _ _ hH1 hH2
        _ ≤ traceNorm (A - A') + ϵ ⟨t, htT⟩ :=
            add_le_add (TN.chan_tn _ (hΛ _) _ hHA)
              (le_trans (TN.dnorm_ge _ _ (hΛ _) (hΛ' _) A' hA') (hϵ _))
        _ ≤ ϵ ⟨t, htT⟩ + ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t), ϵ s := by
            linarith [ih (by omega)]
  have h1 : traceNorm (chainChan V Λ ρ - chainChan V Λ' ρ) ≤ ∑ t, ϵ t := by
    have := hmain T le_rfl
    have hf : Finset.univ.filter (fun s : Fin T => s.val < T) = Finset.univ := by
      ext s; simp [s.isLt]
    rw [hf] at this
    exact this
  refine ⟨h1, ?_⟩
  intro Y _ M hM hMs
  set D := chainChan V Λ ρ - chainChan V Λ' ρ with hDdef
  have hD : D.IsHermitian :=
    (TN.herm_density (hdens Λ hΛ T)).sub (TN.herm_density (hdens Λ' hΛ' T))
  have hre : ∀ y, (M y * chainChan V Λ ρ).trace.re - (M y * chainChan V Λ' ρ).trace.re =
      (M y * D).trace.re := by
    intro y; rw [hDdef, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  simp_rw [hre]
  let sg : Y → ℝ := fun y => if 0 ≤ (M y * D).trace.re then 1 else -1
  let W : Matrix S S ℂ := ∑ y, ((sg y : ℝ) : ℂ) • M y
  have hW : TN.Contr W := by
    intro v
    have hpos : ∀ y, 0 ≤ (ip v (M y *ᵥ v)).re := by
      intro y
      have h0 := (hM y).dotProduct_mulVec_nonneg v
      have e : ip v (M y *ᵥ v) = star v ⬝ᵥ (M y *ᵥ v) := by unfold ip dotProduct; rfl
      rw [e]; exact (Complex.nonneg_iff.mp h0).1
    have e1 : ip v (W *ᵥ v) = ∑ y, ((sg y : ℝ) : ℂ) * ip v (M y *ᵥ v) := by
      simp only [W, Matrix.sum_mulVec, Matrix.smul_mulVec]
      rw [← TN.ip_sum_right']
      simp_rw [TN.ip_smul_right]
    have e2 : ∑ y, (ip v (M y *ᵥ v)).re = TN.nsq v := by
      rw [← Complex.re_sum, TN.ip_sum_right' v (fun y => M y *ᵥ v), ← Matrix.sum_mulVec, hMs,
        Matrix.one_mulVec, TN.ip_self, Complex.ofReal_re]
    rw [e1, Complex.re_sum, ← e2]
    calc |∑ y, (((sg y : ℝ) : ℂ) * ip v (M y *ᵥ v)).re|
        ≤ ∑ y, |(((sg y : ℝ) : ℂ) * ip v (M y *ᵥ v)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, (ip v (M y *ᵥ v)).re := by
          apply Finset.sum_le_sum; intro y _
          rw [Complex.re_ofReal_mul, abs_mul]
          have : |sg y| = 1 := by simp only [sg]; split_ifs <;> simp
          rw [this, one_mul, abs_of_nonneg (hpos y)]
  have hWtr : (W * D).trace.re = ∑ y, |(M y * D).trace.re| := by
    simp only [W, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    apply Finset.sum_congr rfl; intro y _
    simp only [sg]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push_neg at h; rw [abs_of_neg h]; ring
  have hle : ∑ y, |(M y * D).trace.re| ≤ traceNorm D := by
    rw [← hWtr]; exact le_trans (le_abs_self _) (TN.re_trace_le D hD W hW)
  have hnn := TN.tn_nonneg D
  linarith
