-- Prove2me | solution 1 for ApproxQCA1D.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:04.936842+00:00
-- url     : https://prove2.me/submissions/46839eb4-bded-44fe-943e-33c3c6678a7a

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg
import Definitions.hex_e7.hex_1b.Def_ApproxQCA1D_SpinChain

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

open ApproxQCA1D

namespace P23

section SiteOps
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma sum_update (τ : Config d) (x : S) (F : Config d → ℂ) :
    ∑ ρ : Config d, (if ∀ y, y ≠ x → ρ y = τ y then F ρ else 0)
      = ∑ c : Fin (d x), F (Function.update τ x c) := by
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun ρ : Config d => ∀ y, y ≠ x → ρ y = τ y)
      = Finset.univ.image (fun c => Function.update τ x c) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨ρ x, ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · rw [Function.update_of_ne hy, h y hy]
    · rintro ⟨c, rfl⟩ y hy
      rw [Function.update_of_ne hy]
  rw [himg, Finset.sum_image]
  intro c _ c' _ h
  have := congrFun h x
  simpa using this

lemma siteOp_apply (x : S) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) (σ τ : Config d) :
    siteOp d x m σ τ = if ∀ y, y ≠ x → σ y = τ y then m (σ x) (τ x) else 0 := rfl

lemma siteOp_mul (x : S) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x m * siteOp d x m' = siteOp d x (m * m') := by
  ext σ τ
  rw [Matrix.mul_apply, siteOp_apply x (m * m')]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos h, Matrix.mul_apply]
    have e : ∀ ρ : Config d, siteOp d x m σ ρ * siteOp d x m' ρ τ
        = if ∀ y, y ≠ x → ρ y = τ y then m (σ x) (ρ x) * m' (ρ x) (τ x) else 0 := by
      intro ρ
      rw [siteOp_apply, siteOp_apply]
      by_cases hρ : ∀ y, y ≠ x → ρ y = τ y
      · rw [if_pos hρ, if_pos hρ, if_pos (fun y hy => (h y hy).trans (hρ y hy).symm)]
      · rw [if_neg hρ, if_neg hρ, mul_zero]
    simp only [e]
    rw [sum_update τ x]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [siteOp_apply, siteOp_apply]
    by_cases h1 : ∀ y, y ≠ x → σ y = ρ y
    · by_cases h2 : ∀ y, y ≠ x → ρ y = τ y
      · exact absurd (fun y hy => (h1 y hy).trans (h2 y hy)) h
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma siteOp_mul_ne {x y : S} (hxy : x ≠ y) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (m' : Matrix (Fin (d y)) (Fin (d y)) ℂ) (σ τ : Config d) :
    (siteOp d x m * siteOp d y m') σ τ
      = if ∀ z, z ≠ x → z ≠ y → σ z = τ z then m (σ x) (τ x) * m' (σ y) (τ y) else 0 := by
  rw [Matrix.mul_apply]
  have e : ∀ ρ : Config d, siteOp d x m σ ρ * siteOp d y m' ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then
          (if ∀ z, z ≠ x → σ z = ρ z then m (σ x) (ρ x) else 0) * m' (ρ y) (τ y) else 0 := by
    intro ρ
    rw [siteOp_apply, siteOp_apply]
    by_cases hρ : ∀ z, z ≠ y → ρ z = τ z
    · rw [if_pos hρ, if_pos hρ]
    · rw [if_neg hρ, if_neg hρ, mul_zero]
  simp only [e]
  rw [sum_update τ y]
  simp only [Function.update_self, Function.update_of_ne hxy]
  rw [Finset.sum_eq_single (σ y)]
  · by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
    · rw [if_pos h, if_pos]
      intro z hz
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [Function.update_of_ne hzy]; exact h z hz hzy
    · rw [if_neg h, if_neg]
      · simp
      · intro h'
        apply h
        intro z hz hzy
        have := h' z hz
        rwa [Function.update_of_ne hzy] at this
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro h'
    have := h' y (Ne.symm hxy)
    rw [Function.update_self] at this
    exact hc this.symm
  · simp

lemma siteOp_comm {x y : S} (hxy : x ≠ y) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (m' : Matrix (Fin (d y)) (Fin (d y)) ℂ) :
    siteOp d x m * siteOp d y m' = siteOp d y m' * siteOp d x m := by
  ext σ τ
  rw [siteOp_mul_ne hxy, siteOp_mul_ne (Ne.symm hxy)]
  have : (∀ z, z ≠ x → z ≠ y → σ z = τ z) ↔ (∀ z, z ≠ y → z ≠ x → σ z = τ z) :=
    ⟨fun h z h1 h2 => h z h2 h1, fun h z h1 h2 => h z h2 h1⟩
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · rw [if_pos h, if_pos (this.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

lemma siteOp_star (x : S) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (siteOp d x m) = siteOp d x (star m) := by
  ext σ τ
  rw [Matrix.star_apply, siteOp_apply, siteOp_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos (fun y hy => (h y hy).symm), if_pos h, Matrix.star_apply]
  · rw [if_neg (fun h' => h (fun y hy => (h' y hy).symm)), if_neg h, star_zero]

lemma siteOp_add (x : S) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (m + m') = siteOp d x m + siteOp d x m' := by
  ext σ τ
  simp only [Matrix.add_apply, siteOp_apply]
  split_ifs <;> simp

lemma siteOp_smul (x : S) (c : ℂ) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (c • m) = c • siteOp d x m := by
  ext σ τ
  simp only [Matrix.smul_apply, siteOp_apply, smul_eq_mul]
  split_ifs <;> simp

lemma siteOp_zero (x : S) : siteOp d x 0 = 0 := by
  ext σ τ; simp [siteOp_apply]

lemma siteOp_one (x : S) : siteOp d x 1 = 1 := by
  ext σ τ
  rw [siteOp_apply]
  have e1 : (1 : Obs d) σ τ = if σ = τ then 1 else 0 := Matrix.one_apply
  rw [e1]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    by_cases h' : ∀ y, y ≠ x → σ y = τ y
    · rw [if_pos h', Matrix.one_apply_ne]
      intro hx
      apply h
      funext y
      by_cases hy : y = x
      · subst hy; exact hx
      · exact h' y hy
    · rw [if_neg h']

lemma siteOp_sum (x : S) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (∑ i ∈ s, f i) = ∑ i ∈ s, siteOp d x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [siteOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, siteOp_add, ih]

lemma siteOp_mem {X : Set S} {x : S} (hx : x ∈ X) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x m ∈ regionAlg d X :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion hx (Set.mem_range_self m))

lemma region_comm {Y Z : Set S} (h : Disjoint Y Z) {a b : Obs d} (ha : a ∈ regionAlg d Y)
    (hb : b ∈ regionAlg d Z) : a * b = b * a := by
  have h1 : ∀ x ∈ Y, ∀ m : Matrix (Fin (d x)) (Fin (d x)) ℂ,
      regionAlg d Z ≤ StarSubalgebra.centralizer ℂ {siteOp d x m} := by
    intro x hx m
    apply StarAlgebra.adjoin_le
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨z, hz, m', rfl⟩ := hw
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hxz : x ≠ z := fun e => Set.disjoint_left.mp h hx (e ▸ hz)
    exact ⟨siteOp_comm hxz m m', by rw [siteOp_star]; exact siteOp_comm hxz _ _⟩
  have h2 : regionAlg d Y ≤ StarSubalgebra.centralizer ℂ (regionAlg d Z : Set (Obs d)) := by
    apply StarAlgebra.adjoin_le
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨x, hx, m, rfl⟩ := hw
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro g hg
    have k1 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 x hx m hg)) _ rfl
    have k2 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 x hx m (star_mem hg))) _ rfl
    exact ⟨k1.1.symm, k2.1.symm⟩
  have := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h2 ha)) b hb
  exact this.1.symm

end SiteOps

end P23

namespace P23

section SignedPerm

/-- index set of the signed permutation matrices on `Fin k`. -/
abbrev SP (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

def sgnB (b : Bool) : ℂ := if b then -1 else 1

lemma sgnB_xor (p q : Bool) : sgnB (xor p q) = sgnB p * sgnB q := by
  cases p <;> cases q <;> simp [sgnB]

lemma sgnB_sq (p : Bool) : sgnB p * sgnB p = 1 := by cases p <;> simp [sgnB]

lemma star_sgnB (p : Bool) : star (sgnB p) = sgnB p := by cases p <;> simp [sgnB]

/-- the signed permutation matrix. -/
def spU {k : ℕ} (i : SP k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => if a = i.1 b then sgnB (i.2 b) else 0

def spMul {k : ℕ} (i j : SP k) : SP k := (i.1 * j.1, fun b => xor (i.2 (j.1 b)) (j.2 b))

lemma spU_apply {k : ℕ} (i : SP k) (a b : Fin k) :
    spU i a b = if a = i.1 b then sgnB (i.2 b) else 0 := rfl

lemma spU_spMul_apply {k : ℕ} (i j : SP k) (a b : Fin k) :
    spU (spMul i j) a b = if a = i.1 (j.1 b) then sgnB (i.2 (j.1 b)) * sgnB (j.2 b) else 0 := by
  rw [spU_apply, ← sgnB_xor]
  rfl

lemma spU_mul {k : ℕ} (i j : SP k) : spU i * spU j = spU (spMul i j) := by
  ext a b
  rw [Matrix.mul_apply, spU_spMul_apply]
  simp only [spU_apply]
  rw [Finset.sum_eq_single (j.1 b)]
  · rw [if_pos rfl]
    split_ifs <;> simp
  · intro c _ hc; rw [if_neg hc, mul_zero]
  · simp

lemma star_spU_apply {k : ℕ} (i : SP k) (a b : Fin k) :
    star (spU i) a b = if b = i.1 a then sgnB (i.2 a) else 0 := by
  rw [Matrix.star_apply, spU_apply]
  split_ifs <;> simp [star_sgnB]

lemma spU_unit {k : ℕ} (i : SP k) : star (spU i) * spU i = 1 ∧ spU i * star (spU i) = 1 := by
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    simp only [star_spU_apply, spU_apply]
    rw [Finset.sum_eq_single (i.1 a)]
    · rw [if_pos rfl]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, sgnB_sq, Matrix.one_apply_eq]
      · rw [if_neg (fun h => hab (i.1.injective h)), mul_zero, Matrix.one_apply_ne hab]
    · intro c _ hc; rw [if_neg hc, zero_mul]
    · simp
  · ext a b
    rw [Matrix.mul_apply]
    simp only [star_spU_apply, spU_apply]
    rw [Finset.sum_eq_single (i.1.symm a)]
    · rw [if_pos (by simp)]
      by_cases hab : a = b
      · subst hab; rw [if_pos (by simp), sgnB_sq, Matrix.one_apply_eq]
      · rw [if_neg (by simpa using (fun h => hab h.symm)), mul_zero, Matrix.one_apply_ne hab]
    · intro c _ hc
      rw [if_neg, zero_mul]
      intro h; apply hc; rw [h]; simp
    · simp

lemma spU_mem_unitary {k : ℕ} (i : SP k) : spU i ∈ unitary (Matrix (Fin k) (Fin k) ℂ) :=
  Unitary.mem_iff.mpr (spU_unit i)

lemma spMul_bij {k : ℕ} (i : SP k) : Function.Bijective (spMul i) := by
  rw [← Finite.injective_iff_bijective]
  intro j j' h
  simp only [spMul, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj1 : j.1 = j'.1 := mul_left_cancel h1
  refine Prod.ext hj1 ?_
  funext b
  have := congrFun h2 b
  rw [hj1] at this
  cases h3 : j.2 b <;> cases h4 : j'.2 b <;> simp_all

lemma single_eq_spU {k : ℕ} (a b : Fin k) :
    Matrix.single a b (1 : ℂ) = (1 / 2 : ℂ) • (spU (Equiv.swap a b, fun _ => false)
      + spU (Equiv.swap a b, fun c => decide (c ≠ b))) := by
  ext a' c
  simp only [Matrix.smul_apply, Matrix.add_apply, spU_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hc : c = b
  · subst hc
    simp only [Equiv.swap_apply_right, ne_eq, not_true_eq_false, decide_false]
    by_cases ha : a' = a
    · subst ha; simp [sgnB]; norm_num
    · simp [ha, Ne.symm ha]
  · have : decide (c ≠ b) = true := by simp [hc]
    rw [this]
    simp only [sgnB]
    by_cases h : a' = (Equiv.swap a b) c
    · simp [h, hc, Ne.symm hc]
    · simp [h]
      intro h1 h2; exact hc h2.symm

lemma comm_of_spU {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] A) (w : A)
    (h : ∀ i, φ (spU i) * w = w * φ (spU i)) (m : Matrix (Fin k) (Fin k) ℂ) :
    φ m * w = w * φ m := by
  have hs : ∀ a b : Fin k, φ (Matrix.single a b 1) * w = w * φ (Matrix.single a b 1) := by
    intro a b
    rw [single_eq_spU, map_smul, map_add, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      h, h]
  rw [Matrix.matrix_eq_sum_single m]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [show Matrix.single a b (m a b) = m a b • Matrix.single a b 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, smul_mul_assoc, mul_smul_comm, hs]

end SignedPerm

section Averages
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]

/-- the average of the conjugations by a finite family. -/
noncomputable def avgC {J : Type*} [Fintype J] (U : J → A) (w : A) : A :=
  ((Fintype.card J : ℂ)⁻¹) • ∑ j, U j * w * star (U j)

lemma avgC_sub {J : Type*} [Fintype J] (U : J → A) (w w' : A) :
    avgC U (w - w') = avgC U w - avgC U w' := by
  unfold avgC
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [mul_sub, sub_mul]

lemma avgC_star {J : Type*} [Fintype J] [StarModule ℂ A] (U : J → A) (w : A) :
    star (avgC U w) = avgC U (star w) := by
  unfold avgC
  rw [star_smul, star_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl; intro j _
    rw [star_mul, star_mul, star_star, mul_assoc]

lemma avgC_norm_le {J : Type*} [Fintype J] [Nonempty J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (w : A) : ‖avgC U w‖ ≤ ‖w‖ := by
  unfold avgC
  rw [norm_smul]
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have h1 : ‖∑ j, U j * w * star (U j)‖ ≤ ∑ _j : J, ‖w‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)),
      CStarRing.norm_mem_unitary_mul _ (hU j)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have : ‖((Fintype.card J : ℂ))⁻¹‖ = ((Fintype.card J : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [this]
  calc (↑(Fintype.card J))⁻¹ * ‖∑ j, U j * w * star (U j)‖
      ≤ (↑(Fintype.card J))⁻¹ * (↑(Fintype.card J) * ‖w‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖w‖ := by field_simp

lemma avgC_norm_sub {J : Type*} [Fintype J] [Nonempty J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (w : A) (C : ℝ) (h : ∀ j, ‖U j * w - w * U j‖ ≤ C) : ‖w - avgC U w‖ ≤ C := by
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hw : w = ((Fintype.card J : ℂ)⁻¹) • ∑ _j : J, w := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hcard.ne'), one_smul]
  have e : w - avgC U w = ((Fintype.card J : ℂ)⁻¹) • ∑ j, (w * U j - U j * w) * star (U j) := by
    unfold avgC
    nth_rewrite 1 [hw]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    have hu := (Unitary.mem_iff.mp (hU j)).2
    rw [sub_mul, mul_assoc w, hu, mul_one]
  rw [e, norm_smul]
  have h1 : ‖∑ j, (w * U j - U j * w) * star (U j)‖ ≤ ∑ _j : J, C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)), norm_sub_rev]
    exact h j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have : ‖((Fintype.card J : ℂ))⁻¹‖ = ((Fintype.card J : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [this]
  calc (↑(Fintype.card J))⁻¹ * ‖∑ j, (w * U j - U j * w) * star (U j)‖
      ≤ (↑(Fintype.card J))⁻¹ * (↑(Fintype.card J) * C) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C := by field_simp

lemma avgC_comm_of {J : Type*} [Fintype J] (U : J → A) (h : A)
    (hc : ∀ j, h * U j = U j * h ∧ h * star (U j) = star (U j) * h) (w : A) :
    h * avgC U w - avgC U w * h = avgC U (h * w - w * h) := by
  unfold avgC
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  have e1 : h * (U j * w * star (U j)) = U j * (h * w) * star (U j) := by
    rw [← mul_assoc, ← mul_assoc, (hc j).1, mul_assoc (U j) h w]
  have e2 : U j * w * star (U j) * h = U j * (w * h) * star (U j) := by
    rw [mul_assoc, (hc j).2.symm, ← mul_assoc, mul_assoc (U j) w h]
  rw [e1, e2, ← sub_mul, ← mul_sub]

lemma avgC_invariant {J : Type*} [Fintype J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (φ : J → J → J) (hφ : ∀ i, Function.Bijective (φ i)) (hmul : ∀ i j, U i * U j = U (φ i j))
    (w : A) (i : J) : U i * avgC U w = avgC U w * U i := by
  have key : U i * avgC U w * star (U i) = avgC U w := by
    unfold avgC
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have e : ∀ j, U i * (U j * w * star (U j)) * star (U i) = U (φ i j) * w * star (U (φ i j)) := by
      intro j
      rw [← hmul, star_mul]
      simp only [mul_assoc]
    simp only [e]
    exact Function.Bijective.sum_comp (hφ i) (fun j => U j * w * star (U j))
  have hu := (Unitary.mem_iff.mp (hU i)).1
  calc U i * avgC U w = U i * avgC U w * (star (U i) * U i) := by rw [hu, mul_one]
    _ = (U i * avgC U w * star (U i)) * U i := by simp only [mul_assoc]
    _ = avgC U w * U i := by rw [key]

lemma avgC_prod {I J : Type*} [Fintype I] [Fintype J] (U : I → A) (V : J → A) (w : A) :
    avgC (fun p : I × J => U p.1 * V p.2) w = avgC U (avgC V w) := by
  unfold avgC
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, ← smul_smul]
  congr 1
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [star_mul]
  simp only [mul_assoc]

end Averages

end P23

namespace P23

section RegionCommutant
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma sum_update' (τ : Config d) (x : S) (F : Config d → ℂ) :
    ∑ ρ : Config d, (if ∀ y, y ≠ x → τ y = ρ y then F ρ else 0)
      = ∑ c : Fin (d x), F (Function.update τ x c) := by
  rw [← sum_update τ x F]
  apply Finset.sum_congr rfl
  intro ρ _
  have : (∀ y, y ≠ x → τ y = ρ y) ↔ (∀ y, y ≠ x → ρ y = τ y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y, y ≠ x → ρ y = τ y
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

/-- product matrix units on the sites of `T`. -/
def PU (T : Finset S) (σ0 τ0 : Config d) : Obs d :=
  Matrix.of fun σ τ => if (∀ y ∈ T, σ y = σ0 y ∧ τ y = τ0 y) ∧ (∀ y, y ∉ T → σ y = τ y) then 1 else 0

lemma PU_apply (T : Finset S) (σ0 τ0 σ τ : Config d) :
    PU T σ0 τ0 σ τ = if (∀ y ∈ T, σ y = σ0 y ∧ τ y = τ0 y) ∧ (∀ y, y ∉ T → σ y = τ y) then 1 else 0 :=
  rfl

lemma PU_empty (σ0 τ0 : Config d) : PU ∅ σ0 τ0 = (1 : Obs d) := by
  ext σ τ
  rw [PU_apply]
  have e1 : (1 : Obs d) σ τ = if σ = τ then 1 else 0 := Matrix.one_apply
  rw [e1]
  apply if_congr _ rfl rfl
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, not_false_eq_true, forall_const,
    true_and]
  exact ⟨fun h => funext h, fun h y => congrFun h y⟩

lemma PU_insert {T : Finset S} {y : S} (hy : y ∉ T) (σ0 τ0 : Config d) :
    PU (insert y T) σ0 τ0 = PU T σ0 τ0 * siteOp d y (Matrix.single (σ0 y) (τ0 y) 1) := by
  ext σ τ
  rw [Matrix.mul_apply]
  have e : ∀ ρ : Config d, PU T σ0 τ0 σ ρ * siteOp d y (Matrix.single (σ0 y) (τ0 y) 1) ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then
          PU T σ0 τ0 σ ρ * Matrix.single (σ0 y) (τ0 y) (1 : ℂ) (ρ y) (τ y) else 0 := by
    intro ρ
    rw [siteOp_apply]
    by_cases h : ∀ z, z ≠ y → ρ z = τ z
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  simp only [e]
  rw [sum_update τ y, Finset.sum_eq_single (σ y)]
  · rw [Function.update_self, PU_apply, PU_apply, Matrix.single_apply, ite_zero_mul_ite_zero,
      one_mul]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
      · have hzy : z ≠ y := fun e => hy (e ▸ hz)
        rw [Function.update_of_ne hzy]
        exact h1 z (Finset.mem_insert_of_mem hz)
      · by_cases hzy : z = y
        · subst hzy; rw [Function.update_self]
        · rw [Function.update_of_ne hzy]
          exact h2 z (by simp [hzy, hz])
      · have := h1 y (Finset.mem_insert_self y T)
        exact ⟨this.1.symm, this.2.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨h3.1.symm, h3.2.symm⟩
        · have hzy : z ≠ y := fun e => hy (e ▸ hz')
          have := h1 z hz'
          rw [Function.update_of_ne hzy] at this
          exact this
      · have hzy : z ≠ y := fun e => hz (e ▸ Finset.mem_insert_self y T)
        have hzT : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
        have := h2 z hzT
        rw [Function.update_of_ne hzy] at this
        exact this
  · intro c _ hc
    rw [PU_apply, if_neg, zero_mul]
    rintro ⟨_, h2⟩
    have := h2 y hy
    rw [Function.update_self] at this
    exact hc this.symm
  · simp

lemma PU_mem (T : Finset S) (σ0 τ0 : Config d) : PU T σ0 τ0 ∈ regionAlg d (T : Set S) := by
  induction T using Finset.induction_on with
  | empty => rw [PU_empty]; exact one_mem _
  | insert y T hy ih =>
    rw [PU_insert hy]
    refine mul_mem (regionAlg_mono d (by simp [Set.subset_insert]) ih) (siteOp_mem (by simp) _)

lemma entry_rel {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    (σ τ : Config d) (a b : Fin (d y)) :
    (if σ y = a then w (Function.update σ y b) τ else 0)
      = (if τ y = b then w σ (Function.update τ y a) else 0) := by
  have h := congrFun (congrFun (hw (Matrix.single a b 1)) σ) τ
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have e1 : ∀ ρ : Config d, siteOp d y (Matrix.single a b 1) σ ρ * w ρ τ
      = if ∀ z, z ≠ y → σ z = ρ z then Matrix.single a b (1 : ℂ) (σ y) (ρ y) * w ρ τ else 0 := by
    intro ρ; rw [siteOp_apply]; split_ifs <;> simp
  have e2 : ∀ ρ : Config d, w σ ρ * siteOp d y (Matrix.single a b 1) ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then w σ ρ * Matrix.single a b (1 : ℂ) (ρ y) (τ y) else 0 := by
    intro ρ; rw [siteOp_apply]; split_ifs <;> simp
  simp only [e1, e2] at h
  rw [sum_update' σ y, sum_update τ y] at h
  simp only [Function.update_self, Matrix.single_apply] at h
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a] at h
  · by_cases h1 : σ y = a
    · by_cases h2 : τ y = b
      · simp only [h1, h2, and_self, if_true, one_mul, mul_one] at h ⊢; exact h
      · simp only [h1, h2, and_true, if_true, if_false, one_mul, mul_zero, true_and] at h ⊢
        simpa [Ne.symm h2] using h
    · by_cases h2 : τ y = b
      · simp only [h1, h2, if_true, if_false] at h ⊢
        simpa [Ne.symm h1] using h
      · simp [h1, h2]
  · intro c _ hc; simp [Ne.symm hc]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

lemma entry_zero {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    {σ τ : Config d} (h : σ y ≠ τ y) : w σ τ = 0 := by
  have := entry_rel hw σ τ (σ y) (σ y)
  rw [if_pos rfl, Function.update_eq_self, if_neg (Ne.symm h)] at this
  exact this

lemma entry_inv {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    {σ τ : Config d} (h : σ y = τ y) (c : Fin (d y)) :
    w (Function.update σ y c) (Function.update τ y c) = w σ τ := by
  have := entry_rel hw (Function.update σ y c) τ c (σ y)
  rw [Function.update_self, if_pos rfl, Function.update_idem, Function.update_eq_self,
    if_pos h.symm] at this
  exact this.symm

lemma mem_region_of_comm (hd : ∀ x, 0 < d x) (Y : Set S) (w : Obs d)
    (hw : ∀ y, y ∉ Y → ∀ m, siteOp d y m * w = w * siteOp d y m) : w ∈ regionAlg d Y := by
  classical
  set θ : Config d := fun x => ⟨0, hd x⟩ with hθ
  set T : Finset S := Y.toFinset with hT
  have hTY : ∀ y, y ∈ T ↔ y ∈ Y := fun y => Set.mem_toFinset
  set mix : Config d → Config d := fun σ y => if y ∈ T then σ y else θ y with hmix
  -- moving the coordinates off `Y` to `θ`
  have hmove : ∀ F : Finset S, (∀ y ∈ F, y ∉ Y) → ∀ σ τ : Config d, (∀ y ∈ F, σ y = τ y) →
      w (fun y => if y ∈ F then θ y else σ y) (fun y => if y ∈ F then θ y else τ y) = w σ τ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ σ τ _
      simp
    | insert y F hy ih =>
      intro hF σ τ hστ
      have e1 : ∀ ρ : Config d, (fun z => if z ∈ insert y F then θ z else ρ z)
          = Function.update (fun z => if z ∈ F then θ z else ρ z) y (θ y) := by
        intro ρ
        funext z
        by_cases hz : z = y
        · subst hz; simp
        · rw [Function.update_of_ne hz]; simp [hz]
      rw [e1 σ, e1 τ, entry_inv (hw y (hF y (Finset.mem_insert_self y F)))]
      · exact ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)) σ τ
          (fun z hz => hστ z (Finset.mem_insert_of_mem hz))
      · simp only [hy, if_false]
        exact hστ y (Finset.mem_insert_self y F)
  have hmix_eq : ∀ σ : Config d, mix σ = fun y => if y ∈ (Finset.univ \ T) then θ y else σ y := by
    intro σ; funext y; by_cases hy : y ∈ T <;> simp [hmix, hy]
  set R := Finset.univ.filter (fun σ0 : Config d => ∀ y, y ∉ T → σ0 y = θ y) with hR
  have hmixR : ∀ σ, mix σ ∈ R := by
    intro σ; simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy; simp [hmix, hy]
  have hexp : w = ∑ σ0 ∈ R, ∑ τ0 ∈ R, w σ0 τ0 • PU T σ0 τ0 := by
    ext σ τ
    rw [Matrix.sum_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (mix σ)]
    · rw [Finset.sum_eq_single (mix τ)]
      · rw [PU_apply]
        by_cases hoff : ∀ y, y ∉ T → σ y = τ y
        · rw [if_pos ⟨fun y hy => by simp [hmix, hy], hoff⟩, mul_one, hmix_eq, hmix_eq]
          exact (hmove _ (fun y hy => by simpa [hTY] using hy) σ τ
            (fun y hy => hoff y (by simpa using hy))).symm
        · rw [if_neg (fun h => hoff h.2), mul_zero]
          push Not at hoff
          obtain ⟨y, hyT, hne⟩ := hoff
          exact entry_zero (hw y (by rwa [hTY] at hyT)) hne
      · intro τ0 hτ0 hne
        rw [PU_apply, if_neg, mul_zero]
        rintro ⟨h1, _⟩
        apply hne
        funext y
        by_cases hy : y ∈ T
        · simp [hmix, hy, (h1 y hy).2]
        · simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hτ0
          simp [hmix, hy, hτ0 y hy]
      · intro h; exact absurd (hmixR τ) h
    · intro σ0 hσ0 hne
      apply Finset.sum_eq_zero
      intro τ0 _
      rw [PU_apply, if_neg, mul_zero]
      rintro ⟨h1, _⟩
      apply hne
      funext y
      by_cases hy : y ∈ T
      · simp [hmix, hy, (h1 y hy).1]
      · simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hσ0
        simp [hmix, hy, hσ0 y hy]
    · intro h; exact absurd (hmixR σ) h
  rw [hexp]
  have hTY' : (T : Set S) = Y := by rw [hT, Set.coe_toFinset]
  refine sum_mem fun σ0 _ => sum_mem fun τ0 _ => ?_
  refine SMulMemClass.smul_mem _ ?_
  rw [← hTY']
  exact PU_mem T σ0 τ0

end RegionCommutant

end P23

namespace P23

section RegionExpectation
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma siteOp_spU_unitary (y : S) (i : SP (d y)) : siteOp d y (spU i) ∈ unitary (Obs d) := by
  rw [Unitary.mem_iff, siteOp_star, siteOp_mul, siteOp_mul, (spU_unit i).1, (spU_unit i).2,
    siteOp_one]
  exact ⟨rfl, rfl⟩

lemma siteOp_spU_mul (y : S) (i j : SP (d y)) :
    siteOp d y (spU i) * siteOp d y (spU j) = siteOp d y (spU (spMul i j)) := by
  rw [siteOp_mul, spU_mul]

/-- `siteOp` as a linear map. -/
def siteOpL (y : S) : Matrix (Fin (d y)) (Fin (d y)) ℂ →ₗ[ℂ] Obs d where
  toFun := siteOp d y
  map_add' := siteOp_add y
  map_smul' := siteOp_smul y

lemma avgC_zero {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
    {J : Type*} [Fintype J] (U : J → A) : avgC U 0 = 0 := by
  unfold avgC; simp

/-- iterated single-site averages over a list of sites. -/
noncomputable def EL : List S → Obs d → Obs d
  | [] => fun w => w
  | (y :: L) => fun w => avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w)

lemma EL_single_avg (L : List S) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (U : J → Obs d),
      (∀ j, U j ∈ unitary (Obs d)) ∧ (∀ j, U j ∈ regionAlg d {y | y ∈ L}) ∧
      ∀ w, EL L w = avgC U w := by
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => one_mem _,
      fun _ => one_mem _, fun w => ?_⟩
    simp [EL, avgC]
  | cons y L ih =>
    obtain ⟨J, hJ, hJn, U, hU1, hU2, hU3⟩ := ih
    refine ⟨SP (d y) × J, inferInstance, inferInstance,
      fun p => siteOp d y (spU p.1) * U p.2, fun p => ?_, fun p => ?_, fun w => ?_⟩
    · exact mul_mem (siteOp_spU_unitary y p.1) (hU1 p.2)
    · refine mul_mem (siteOp_mem (by simp) _) (regionAlg_mono d ?_ (hU2 p.2))
      intro z hz; simp only [Set.mem_setOf_eq, List.mem_cons] at hz ⊢; exact Or.inr hz
    · have hp := avgC_prod (fun i : SP (d y) => siteOp d y (spU i)) U w
      rw [hp]
      show avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w) = _
      rw [hU3]

lemma EL_comm (L : List S) (hL : L.Nodup) (w : Obs d) :
    ∀ y ∈ L, ∀ m, siteOp d y m * EL L w = EL L w * siteOp d y m := by
  induction L with
  | nil => intro y hy; simp at hy
  | cons y L ih =>
    intro z hz m
    have hnd := List.nodup_cons.mp hL
    -- commutation with the signed permutations at `z`
    have key : ∀ i : SP (d z), siteOp d z (spU i) * EL (y :: L) w = EL (y :: L) w * siteOp d z (spU i) := by
      intro i
      show siteOp d z (spU i) * avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w)
        = avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w) * siteOp d z (spU i)
      by_cases hzy : z = y
      · subst hzy
        exact avgC_invariant _ (fun j => siteOp_spU_unitary z j) spMul spMul_bij
          (siteOp_spU_mul z) _ i
      · have hzL : z ∈ L := by
          rcases List.mem_cons.mp hz with h | h
          · exact absurd h hzy
          · exact h
        have hc : ∀ j : SP (d y), siteOp d z (spU i) * siteOp d y (spU j)
            = siteOp d y (spU j) * siteOp d z (spU i) ∧
            siteOp d z (spU i) * star (siteOp d y (spU j))
              = star (siteOp d y (spU j)) * siteOp d z (spU i) := by
          intro j
          refine ⟨siteOp_comm hzy _ _, ?_⟩
          rw [siteOp_star]; exact siteOp_comm hzy _ _
        have h1 := avgC_comm_of (fun j : SP (d y) => siteOp d y (spU j)) (siteOp d z (spU i)) hc
          (EL L w)
        rw [ih hnd.2 z hzL (spU i), sub_self, avgC_zero] at h1
        exact sub_eq_zero.mp h1
    exact comm_of_spU (siteOpL z) (EL (y :: L) w) key m

lemma EL_mem (hd : ∀ x, 0 < d x) (Y : Set S) (L : List S) (hL : L.Nodup)
    (hcov : ∀ y, y ∉ Y → y ∈ L) (w : Obs d) : EL L w ∈ regionAlg d Y := by
  apply mem_region_of_comm hd Y
  intro y hy m
  exact EL_comm L hL w y (hcov y hy) m

lemma EL_norm (Y : Set S) (L : List S) (hsub : ∀ y ∈ L, y ∉ Y) (w : Obs d) (C : ℝ)
    (h : ∀ g ∈ regionAlg d Yᶜ, g ∈ unitary (Obs d) → ‖g * w - w * g‖ ≤ C) :
    ‖w - EL L w‖ ≤ C := by
  obtain ⟨J, hJ, hJn, U, hU1, hU2, hU3⟩ := EL_single_avg (d := d) L
  rw [hU3]
  apply avgC_norm_sub U hU1 w C
  intro j
  apply h _ _ (hU1 j)
  refine regionAlg_mono d ?_ (hU2 j)
  intro z hz
  exact hsub z hz

end RegionExpectation

end P23

namespace P23

section AlphaPart
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ} (S₀ : Set S)
  (α : regionAlg d S₀ →⋆ₐ[ℂ] Obs d)

/-- `siteOp` into the domain algebra. -/
def siteOpS {x : S} (hx : x ∈ S₀) : Matrix (Fin (d x)) (Fin (d x)) ℂ →ₗ[ℂ] regionAlg d S₀ where
  toFun m := ⟨siteOp d x m, siteOp_mem hx m⟩
  map_add' m m' := Subtype.ext (siteOp_add x m m')
  map_smul' c m := Subtype.ext (siteOp_smul x c m)

lemma siteOpS_coe {x : S} (hx : x ∈ S₀) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    ((siteOpS S₀ hx m : regionAlg d S₀) : Obs d) = siteOp d x m := rfl

lemma alpha_site_comm {x x' : S} (hx : x ∈ S₀) (hx' : x' ∈ S₀) (hne : x ≠ x')
    (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) (m' : Matrix (Fin (d x')) (Fin (d x')) ℂ) :
    α (siteOpS S₀ hx m) * α (siteOpS S₀ hx' m') = α (siteOpS S₀ hx' m') * α (siteOpS S₀ hx m) := by
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (siteOp_comm hne m m')

lemma alpha_site_star {x : S} (hx : x ∈ S₀) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (α (siteOpS S₀ hx m)) = α (siteOpS S₀ hx (star m)) := by
  rw [← map_star]
  congr 1
  exact Subtype.ext (siteOp_star x m)

lemma alpha_site_mul {x : S} (hx : x ∈ S₀) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    α (siteOpS S₀ hx m) * α (siteOpS S₀ hx m') = α (siteOpS S₀ hx (m * m')) := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext (siteOp_mul x m m')

lemma alpha_site_one {x : S} (hx : x ∈ S₀) : α (siteOpS S₀ hx 1) = 1 := by
  rw [← map_one α]
  congr 1
  exact Subtype.ext (siteOp_one x)

open Classical in
/-- the unitaries `α(u_x(i))`. -/
noncomputable def Hg (x : S) (i : SP (d x)) : Obs d :=
  if h : x ∈ S₀ then α (siteOpS S₀ h (spU i)) else 1

lemma Hg_pos {x : S} (hx : x ∈ S₀) (i : SP (d x)) : Hg S₀ α x i = α (siteOpS S₀ hx (spU i)) := by
  unfold Hg; rw [dif_pos hx]

lemma Hg_unitary (x : S) (i : SP (d x)) : Hg S₀ α x i ∈ unitary (Obs d) := by
  by_cases hx : x ∈ S₀
  · rw [Hg_pos S₀ α hx, Unitary.mem_iff, alpha_site_star, alpha_site_mul, alpha_site_mul,
      (spU_unit i).1, (spU_unit i).2, alpha_site_one]
    exact ⟨rfl, rfl⟩
  · unfold Hg; rw [dif_neg hx]; exact one_mem _

lemma Hg_mul {x : S} (hx : x ∈ S₀) (i j : SP (d x)) :
    Hg S₀ α x i * Hg S₀ α x j = Hg S₀ α x (spMul i j) := by
  rw [Hg_pos S₀ α hx, Hg_pos S₀ α hx, Hg_pos S₀ α hx, alpha_site_mul, spU_mul]

lemma Hg_comm {x x' : S} (hx : x ∈ S₀) (hx' : x' ∈ S₀) (hne : x ≠ x') (i : SP (d x))
    (j : SP (d x')) :
    Hg S₀ α x i * Hg S₀ α x' j = Hg S₀ α x' j * Hg S₀ α x i ∧
      Hg S₀ α x i * star (Hg S₀ α x' j) = star (Hg S₀ α x' j) * Hg S₀ α x i := by
  rw [Hg_pos S₀ α hx, Hg_pos S₀ α hx', alpha_site_star]
  exact ⟨alpha_site_comm S₀ α hx hx' hne _ _, alpha_site_comm S₀ α hx hx' hne _ _⟩

/-- iterated averages over the images of the site unitaries. -/
noncomputable def Gav : List S → Obs d → Obs d
  | [] => fun w => w
  | (x :: xs) => fun w => avgC (Hg S₀ α x) (Gav xs w)

lemma Gav_norm_le (xs : List S) (w : Obs d) : ‖Gav S₀ α xs w‖ ≤ ‖w‖ := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (avgC_norm_le _ (Hg_unitary S₀ α x) _).trans ih

lemma Gav_star (xs : List S) (w : Obs d) : star (Gav S₀ α xs w) = Gav S₀ α xs (star w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show star (avgC (Hg S₀ α x) (Gav S₀ α xs w)) = avgC (Hg S₀ α x) (Gav S₀ α xs (star w))
    rw [avgC_star, ih]

lemma Gav_comm_of (xs : List S) (h : Obs d)
    (hh : ∀ x ∈ xs, ∀ i, h * Hg S₀ α x i = Hg S₀ α x i * h ∧
      h * star (Hg S₀ α x i) = star (Hg S₀ α x i) * h) (w : Obs d) :
    h * Gav S₀ α xs w - Gav S₀ α xs w * h = Gav S₀ α xs (h * w - w * h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show h * avgC (Hg S₀ α x) (Gav S₀ α xs w) - avgC (Hg S₀ α x) (Gav S₀ α xs w) * h
      = avgC (Hg S₀ α x) (Gav S₀ α xs (h * w - w * h))
    rw [avgC_comm_of _ h (hh x (List.mem_cons_self ..)),
      ih (fun x' hx' i => hh x' (List.mem_cons_of_mem _ hx') i)]

lemma Gav_comm (xs : List S) (hnd : xs.Nodup) (hS : ∀ x ∈ xs, x ∈ S₀) (w : Obs d) :
    ∀ x ∈ xs, ∀ i, Hg S₀ α x i * Gav S₀ α xs w = Gav S₀ α xs w * Hg S₀ α x i := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y xs ih =>
    intro x hx i
    have hnd' := List.nodup_cons.mp hnd
    show Hg S₀ α x i * avgC (Hg S₀ α y) (Gav S₀ α xs w) = avgC (Hg S₀ α y) (Gav S₀ α xs w) * Hg S₀ α x i
    by_cases hxy : x = y
    · subst hxy
      exact avgC_invariant _ (Hg_unitary S₀ α x) spMul spMul_bij
        (Hg_mul S₀ α (hS x (List.mem_cons_self ..))) _ i
    · have hxs : x ∈ xs := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxy
        · exact h
      have h1 := avgC_comm_of (Hg S₀ α y) (Hg S₀ α x i)
        (fun j => Hg_comm S₀ α (hS x hx) (hS y (List.mem_cons_self ..)) hxy i j) (Gav S₀ α xs w)
      rw [ih hnd'.2 (fun z hz => hS z (List.mem_cons_of_mem _ hz)) x hxs i, sub_self,
        avgC_zero] at h1
      exact sub_eq_zero.mp h1

lemma Gav_dist (xs : List S) (hnd : xs.Nodup) (hS : ∀ x ∈ xs, x ∈ S₀) (g : Obs d) (η : ℝ)
    (hb : ∀ x ∈ xs, ∀ i, ‖Hg S₀ α x i * g - g * Hg S₀ α x i‖ ≤ η) :
    ‖g - Gav S₀ α xs g‖ ≤ η * xs.length := by
  induction xs with
  | nil => simp [Gav]
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hS' : ∀ z ∈ xs, z ∈ S₀ := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    have ih' := ih hnd'.2 hS' (fun z hz i => hb z (List.mem_cons_of_mem _ hz) i)
    have h2 : ‖Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ ≤ η := by
      apply avgC_norm_sub _ (Hg_unitary S₀ α x) _ η
      intro i
      have hc : ∀ z ∈ xs, ∀ j, Hg S₀ α x i * Hg S₀ α z j = Hg S₀ α z j * Hg S₀ α x i ∧
          Hg S₀ α x i * star (Hg S₀ α z j) = star (Hg S₀ α z j) * Hg S₀ α x i := by
        intro z hz j
        have hxz : x ≠ z := fun e => hnd'.1 (e ▸ hz)
        exact Hg_comm S₀ α (hS x (List.mem_cons_self ..)) (hS' z hz) hxz i j
      rw [Gav_comm_of S₀ α xs _ hc g]
      exact (Gav_norm_le S₀ α xs _).trans (hb x (List.mem_cons_self ..) i)
    show ‖g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ ≤ η * (x :: xs).length
    rw [List.length_cons, Nat.cast_succ]
    calc ‖g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖
        = ‖(g - Gav S₀ α xs g) + (Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g))‖ := by
          congr 1; abel
      _ ≤ ‖g - Gav S₀ α xs g‖ + ‖Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ := norm_add_le _ _
      _ ≤ η * xs.length + η := add_le_add ih' h2
      _ = η * (xs.length + 1) := by ring

/-- commutation with all images of site operators propagates to the image of a region. -/
lemma alpha_region_mem {X : Set S} (hX : X ⊆ S₀) (C : StarSubalgebra ℂ (Obs d))
    (hC : ∀ x (hx : x ∈ X), ∀ m, α (siteOpS S₀ (hX hx) m) ∈ C) (a : regionAlg d S₀)
    (ha : (a : Obs d) ∈ regionAlg d X) : α a ∈ C := by
  have key : ∀ (w : Obs d) (hw : w ∈ regionAlg d X), α ⟨w, regionAlg_mono d hX hw⟩ ∈ C := by
    intro w hw
    induction hw using StarAlgebra.adjoin_induction with
    | mem w hw' =>
      simp only [Set.mem_iUnion, Set.mem_range] at hw'
      obtain ⟨x, hx, m, rfl⟩ := hw'
      exact hC x hx m
    | algebraMap r =>
      have : (⟨algebraMap ℂ (Obs d) r, regionAlg_mono d hX (algebraMap_mem _ r)⟩ : regionAlg d S₀)
          = algebraMap ℂ (regionAlg d S₀) r := rfl
      rw [this, AlgHomClass.commutes]
      exact algebraMap_mem C r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, regionAlg_mono d hX (add_mem hx hy)⟩ : regionAlg d S₀)
          = ⟨x, regionAlg_mono d hX hx⟩ + ⟨y, regionAlg_mono d hX hy⟩ := rfl
      rw [this, map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, regionAlg_mono d hX (mul_mem hx hy)⟩ : regionAlg d S₀)
          = ⟨x, regionAlg_mono d hX hx⟩ * ⟨y, regionAlg_mono d hX hy⟩ := rfl
      rw [this, map_mul]
      exact mul_mem ihx ihy
    | star x hx ihx =>
      have : (⟨star x, regionAlg_mono d hX (star_mem hx)⟩ : regionAlg d S₀)
          = star ⟨x, regionAlg_mono d hX hx⟩ := rfl
      rw [this, map_star]
      exact star_mem ihx
  have := key (a : Obs d) ha
  simpa using this

end AlphaPart

end P23

/-- Proposition 2.3 (arXiv:2603.08702v1, p. 3). An `(ε, r)`-locality-preserving homomorphism
`α : A_{S₀} → A_Ω` satisfies `α(A_X) ⊂_δ A_{X^{+r}}` for each `X ⊆ S₀`, where `δ = 4ε|X|`. -/
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (d : S → ℕ) (hd : ∀ x, 0 < d x)
    (δ : S → S → ℝ) (S₀ : Set S) (α : regionAlg d S₀ →⋆ₐ[ℂ] Obs d) (ε r : ℝ)
    (hα : IsLocPres δ α ε r) (X : Set S) (hX : X ⊆ S₀) :
    NearIncl (imgOf α (regionAlg d X)) (regionAlg d (nbhd δ X r)) (4 * ε * X.ncard) := by
  classical
  haveI : Nonempty (Config d) := ⟨fun x => ⟨0, hd x⟩⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := hz
  set Y := nbhd δ X r with hY
  obtain ⟨xs, hxs_nd, hxs⟩ : ∃ xs : List S, xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ X :=
    ⟨X.toFinset.toList, Finset.nodup_toList _, fun x => by simp⟩
  have hlen : (xs.length : ℝ) = X.ncard := by
    have h1 : xs.toFinset = X.toFinset := by ext x; simp [hxs]
    have h2 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hxs_nd
    rw [Set.ncard_eq_toFinset_card', ← h1, h2]
  obtain ⟨L, hL_nd, hL⟩ : ∃ L : List S, L.Nodup ∧ ∀ y, y ∈ L ↔ y ∉ Y :=
    ⟨(Finset.univ.filter (fun y => y ∉ Y)).toList, Finset.nodup_toList _, fun y => by simp⟩
  refine ⟨P23.EL L (α a), P23.EL_mem hd Y L hL_nd (fun y hy => (hL y).mpr hy) _, ?_⟩
  apply P23.EL_norm Y L (fun y hy => (hL y).mp hy) (α a)
  intro g hg hgu
  have hS : ∀ x ∈ xs, x ∈ S₀ := fun x hx => hX ((hxs x).mp hx)
  have hg1 : ‖g‖ = 1 := CStarRing.norm_of_mem_unitary hgu
  -- each image of a site unitary almost commutes with `g`
  have hb : ∀ x ∈ xs, ∀ i, ‖P23.Hg S₀ α x i * g - g * P23.Hg S₀ α x i‖ ≤ 2 * ε := by
    intro x hx i
    have hxX := (hxs x).mp hx
    have hxS := hX hxX
    have hhu : P23.Hg S₀ α x i ∈ unitary (Obs d) := P23.Hg_unitary S₀ α x i
    rw [P23.Hg_pos S₀ α hxS] at hhu ⊢
    set h := α (P23.siteOpS S₀ hxS (P23.spU i))
    have hmem : h ∈ imgOf α (siteAlg d x) :=
      ⟨P23.siteOpS S₀ hxS (P23.spU i), P23.siteOp_mem (Set.mem_singleton x) _, rfl⟩
    obtain ⟨b, hbmem, hbd⟩ := hα x hxS h hmem
    have hsub : nbhd δ {x} r ⊆ Y := by
      rintro y ⟨x', hx', hle⟩
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact ⟨_, hxX, hle⟩
    have hbY : b ∈ regionAlg d Y := regionAlg_mono d hsub hbmem
    have hbg : b * g = g * b := P23.region_comm disjoint_compl_right hbY hg
    have hn1 : ‖h‖ = 1 := CStarRing.norm_of_mem_unitary hhu
    have e : h * g - g * h = (h - b) * g - g * (h - b) := by
      rw [sub_mul, mul_sub, hbg]; abel
    rw [e]
    calc ‖(h - b) * g - g * (h - b)‖ ≤ ‖(h - b) * g‖ + ‖g * (h - b)‖ := norm_sub_le _ _
      _ ≤ ‖h - b‖ * ‖g‖ + ‖g‖ * ‖h - b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖h - b‖ := by rw [hg1]; ring
      _ ≤ 2 * (ε * ‖h‖) := by linarith
      _ = 2 * ε := by rw [hn1]; ring
  set g' := P23.Gav S₀ α xs g with hg'
  have hdist : ‖g - g'‖ ≤ 2 * ε * xs.length := P23.Gav_dist S₀ α xs hxs_nd hS g (2 * ε) hb
  -- `g'` commutes with the image of `A_X`
  have hcomm : ∀ x (hx : x ∈ X), ∀ m, α (P23.siteOpS S₀ (hX hx) m) ∈
      StarSubalgebra.centralizer ℂ ({g'} : Set (Obs d)) := by
    intro x hx m
    rw [StarSubalgebra.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hx' : x ∈ xs := (hxs x).mpr hx
    have key : ∀ w0 : Obs d, (∀ i, P23.Hg S₀ α x i * w0 = w0 * P23.Hg S₀ α x i) →
        w0 * α (P23.siteOpS S₀ (hX hx) m) = α (P23.siteOpS S₀ (hX hx) m) * w0 := by
      intro w0 hw0
      have := P23.comm_of_spU ((α.toAlgHom.toLinearMap).comp (P23.siteOpS S₀ (hX hx))) w0
        (fun i => by
          have h' := hw0 i
          rw [P23.Hg_pos S₀ α (hX hx)] at h'
          exact h') m
      exact this.symm
    refine ⟨key _ (fun i => P23.Gav_comm S₀ α xs hxs_nd hS g x hx' i), ?_⟩
    rw [hg', P23.Gav_star S₀ α xs g]
    exact key _ (fun i => P23.Gav_comm S₀ α xs hxs_nd hS (star g) x hx' i)
  have hz : α a ∈ StarSubalgebra.centralizer ℂ ({g'} : Set (Obs d)) :=
    P23.alpha_region_mem S₀ α hX _ hcomm a ha
  have hgz : g' * α a = α a * g' := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hz g' rfl).1
  have e : g * α a - α a * g = (g - g') * α a - α a * (g - g') := by
    rw [sub_mul, mul_sub, hgz]; abel
  rw [e]
  have hza : 0 ≤ ‖α a‖ := norm_nonneg _
  calc ‖(g - g') * α a - α a * (g - g')‖ ≤ ‖(g - g') * α a‖ + ‖α a * (g - g')‖ := norm_sub_le _ _
    _ ≤ ‖g - g'‖ * ‖α a‖ + ‖α a‖ * ‖g - g'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖g - g'‖ * ‖α a‖ := by ring
    _ ≤ 2 * (2 * ε * xs.length) * ‖α a‖ := by
        apply mul_le_mul_of_nonneg_right _ hza
        linarith
    _ = 4 * ε * X.ncard * ‖α a‖ := by rw [hlen]; ring
