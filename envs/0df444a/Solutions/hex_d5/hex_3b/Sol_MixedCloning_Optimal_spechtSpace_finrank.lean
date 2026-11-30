-- Prove2me | solution 1 for MixedCloning.Optimal.spechtSpace_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:21:01.483148+00:00
-- url     : https://prove2.me/submissions/32aff89f-fc28-44f4-b79e-3ce331bb8d08

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Definitions.hex_f5.hex_05.Def_QAlgorithms_Defs_SpechtModules
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

lemma trace_starProjection {ι : Type} [Fintype ι] (K : Submodule ℂ (EuclideanSpace ℂ ι)) :
    LinearMap.trace ℂ _ (K.starProjection : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).toLinearMap
      = (Module.finrank ℂ K : ℂ) := by
  have h : (K.starProjection : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).toLinearMap =
      K.subtype ∘ₗ K.orthogonalProjection.toLinearMap := rfl
  rw [h, LinearMap.trace_comp_comm']
  have h2 : K.orthogonalProjection.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
    ext x; simp
  rw [h2, LinearMap.trace_id]

lemma char_one {n : ℕ} (lam : Partition n n) :
    spechtCharacter lam 1 = (Module.finrank ℂ (spechtSpace lam) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext g h; simp [leftRegular, Matrix.one_apply, eq_comm]
  rw [hL, Matrix.one_mul, ← trace_starProjection,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ)]
  simp [Matrix.trace, spechtProjection, ket, EuclideanSpace.basisFun_apply]

end MixedCloning.Optimal.SF

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

lemma key_r {n : ℕ} (lam : Partition n n) (r : Fin n → ℝ) :
    ∑ x : Fin n → Fin n, (∏ i, (r (x i) : ℂ)) * isotypicProjector lam x x =
      ∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam), (∏ a, (r (T a) : ℂ)) *
        (Module.finrank ℂ (spechtSpace lam) : ℂ) := by
  have h17 := KWSpectrum.Estimator.eq_17 lam (Matrix.diagonal fun j => (r j : ℂ))
  have h20 := KWSpectrum.Estimator.eq_20 lam 1 (one_mem _) r
  simp only [Matrix.one_mul, star_one, Matrix.mul_one] at h20
  rw [h20] at h17
  rw [← Finset.sum_mul]
  have hR : ((MvPolynomial.eval r (schurPolynomial lam) : ℝ) : ℂ) =
      ∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam), ∏ a, (r (T a) : ℂ) := by
    simp [schurPolynomial, map_sum, map_prod]
  rw [hR] at h17
  rw [← h17, Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
  · congr 1
    simp [piKron, Matrix.diagonal_apply_eq]
  · intro y _ hyx
    have : ∃ i, x i ≠ y i := by
      by_contra h; push_neg at h; exact hyx (funext h).symm
    obtain ⟨i, hi⟩ := this
    rw [mul_eq_zero]; left
    simp only [piKron, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal_apply_ne _ hi])
  · intro h; exact absurd (Finset.mem_univ x) h

end MixedCloning.Optimal.SF

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

lemma incl_excl {n : ℕ} (A : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (-1 : ℂ) ^ (Sᶜ).card * (if A ⊆ S then 1 else 0) =
      if A = Finset.univ then 1 else 0 := by
  have h1 : ∑ S : Finset (Fin n), (-1 : ℂ) ^ (Sᶜ).card * (if A ⊆ S then 1 else 0) =
      ∑ T : Finset (Fin n), (-1 : ℂ) ^ T.card * (if T ⊆ Aᶜ then 1 else 0) := by
    refine Fintype.sum_equiv (Equiv.mk (Compl.compl : Finset (Fin n) → Finset (Fin n)) Compl.compl compl_compl compl_compl) _ _ ?_
    intro S
    simp only [Equiv.coe_fn_mk]
    congr 2
    rw [Finset.subset_compl_comm, compl_compl]
  rw [h1]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have h2 : Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ Aᶜ) = (Aᶜ).powerset := by
    ext T; simp
  rw [h2]
  have h3 := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := Aᶜ))
  push_cast at h3
  rw [h3]
  simp [Finset.compl_eq_empty_iff]

lemma prod_indicator {n : ℕ} {ι : Type} [Fintype ι] (S : Finset (Fin n)) (x : ι → Fin n) :
    (∏ i, (((if x i ∈ S then 1 else 0 : ℝ)) : ℂ)) =
      if Finset.univ.image x ⊆ S then 1 else 0 := by
  simp only [Finset.image_subset_iff, Finset.mem_univ, true_implies]
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero]
  rw [Finset.prod_boole]
  simp

end MixedCloning.Optimal.SF

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

lemma ie_identity {n : ℕ} (lam : Partition n n) :
    ∑ x : Fin n → Fin n, (if Finset.univ.image x = Finset.univ then (1 : ℂ) else 0) *
        isotypicProjector lam x x =
      ∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam),
        (if Finset.univ.image T = Finset.univ then (1 : ℂ) else 0) *
          (Module.finrank ℂ (spechtSpace lam) : ℂ) := by
  have h : ∀ S : Finset (Fin n),
      (-1 : ℂ) ^ (Sᶜ).card * (∑ x : Fin n → Fin n,
        (∏ i, ((if x i ∈ S then 1 else 0 : ℝ) : ℂ)) * isotypicProjector lam x x) =
      (-1 : ℂ) ^ (Sᶜ).card * (∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam),
        (∏ a, ((if T a ∈ S then 1 else 0 : ℝ) : ℂ)) *
          (Module.finrank ℂ (spechtSpace lam) : ℂ)) := fun S => by
    rw [key_r lam (fun j => if j ∈ S then 1 else 0)]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Finset (Fin n)))) rfl (fun S _ => h S)
  simp only [prod_indicator, Finset.mul_sum] at hs
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))] at hs
  simp only [← mul_assoc, ← Finset.sum_mul, incl_excl] at hs
  rw [hs, Finset.sum_mul]

end MixedCloning.Optimal.SF

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

lemma proj_diag_perm {n : ℕ} (lam : Partition n n) (σ : Equiv.Perm (Fin n)) :
    isotypicProjector lam ⇑σ ⇑σ =
      ((Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ)) *
        (Module.finrank ℂ (spechtSpace lam) : ℂ) := by
  unfold isotypicProjector
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [tensorPermutation, char_one, show (Equiv.symm (1 : Equiv.Perm (Fin n))) = 1 from rfl]
  · intro π _ hπ
    rw [Matrix.smul_apply, smul_eq_mul]
    have : ¬ ((⇑σ : Fin n → Fin n) = ⇑σ ∘ ⇑π.symm) := by
      intro h
      apply hπ
      refine Equiv.ext fun i => ?_
      have h2 := congrFun h (π i)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h2
      exact σ.injective h2
    simp [tensorPermutation, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lhs_eval {n : ℕ} (lam : Partition n n) :
    ∑ x : Fin n → Fin n, (if Finset.univ.image x = Finset.univ then (1 : ℂ) else 0) *
        isotypicProjector lam x x = (Module.finrank ℂ (spechtSpace lam) : ℂ) ^ 2 := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hb : ∑ σ : Equiv.Perm (Fin n), isotypicProjector lam ⇑σ ⇑σ =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin n => Finset.univ.image x = Finset.univ),
        isotypicProjector lam x x := by
    apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (⇑σ : Fin n → Fin n))
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.image_univ_of_surjective σ.surjective
    · intro σ _ τ _ h
      exact Equiv.coe_inj.mp h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hs : Function.Surjective x := by
        intro j
        have : j ∈ Finset.univ.image x := by rw [hx]; exact Finset.mem_univ j
        simpa using this
      have hi : Function.Injective x := Finite.injective_iff_surjective.mpr hs
      exact ⟨Equiv.ofBijective x ⟨hi, hs⟩, Finset.mem_univ _, rfl⟩
    · intro σ _; rfl
  rw [← hb]
  simp only [proj_diag_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma card_cast (L : YoungDiagram) (m k : ℕ) (h : m = k) :
    Fintype.card {T : Cell L → Fin m // Function.Bijective T ∧
      (∀ a b : Cell L, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
      (∀ a b : Cell L, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)} =
    Fintype.card {T : Cell L → Fin k // Function.Bijective T ∧
      (∀ a b : Cell L, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
      (∀ a b : Cell L, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)} := by
  subst h; rfl

lemma rhs_count {n : ℕ} (lam : Partition n n) :
    ((Finset.univ.filter (IsSemistandardFilling lam)).filter
      (fun T => Finset.univ.image T = Finset.univ)).card = spechtDim lam.val := by
  have hcard : Fintype.card lam.val.cells = n := by
    rw [Fintype.card_coe]; exact lam.property.1
  rw [Finset.filter_filter, ← Fintype.card_subtype]
  unfold spechtDim
  rw [← card_cast lam.val n lam.val.card lam.property.1.symm]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro T
  have hsurj : Finset.univ.image T = Finset.univ ↔ Function.Surjective T := by
    constructor
    · intro hx j
      have : j ∈ Finset.univ.image T := by rw [hx]; exact Finset.mem_univ j
      simpa using this
    · intro hs; exact Finset.image_univ_of_surjective hs
  have hbij : Function.Bijective T ↔ Function.Surjective T := by
    constructor
    · exact fun h => h.2
    · intro hs
      exact (Fintype.bijective_iff_surjective_and_card T).mpr ⟨hs, by rw [hcard, Fintype.card_fin]⟩
  rw [hsurj, hbij]
  constructor
  · rintro ⟨hT, hs⟩
    have hi : Function.Injective T := ((hbij.mpr hs)).1
    refine ⟨hs, ?_, ?_⟩
    · intro a b h1 h2
      refine lt_of_le_of_ne ((hT a b).1 h1 h2) ?_
      intro he
      have := hi he
      subst this
      exact lt_irrefl _ h2
    · intro a b h1 h2
      exact (hT a b).2 h1 h2
  · rintro ⟨hs, hr, hc⟩
    refine ⟨fun a b => ⟨fun h1 h2 => le_of_lt (hr a b h1 h2), fun h1 h2 => hc a b h1 h2⟩, hs⟩

lemma rowcol_trivial {n : ℕ} (lam : Partition n n) (a b : Equiv.Perm (Fin n))
    (ha : a ∈ rowPermutations lam) (hb : b ∈ columnPermutations lam)
    (hab : (1 : Equiv.Perm (Fin n)) = 1 * a * b) : b = 1 := by
  simp only [rowPermutations, columnPermutations, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hb
  refine Equiv.ext fun i => ?_
  have h1 : a (b i) = i := by
    have := congrArg (fun p : Equiv.Perm (Fin n) => p i) hab
    simp only [Equiv.Perm.coe_one, id_eq, one_mul, Equiv.Perm.coe_mul,
      Function.comp_apply] at this
    exact this.symm
  have hr := ha (b i)
  rw [h1] at hr
  have hc := hb i
  have : (cellNumbering lam).symm (b i) = (cellNumbering lam).symm i :=
    Subtype.ext (Prod.ext hr.symm hc)
  simpa using congrArg (cellNumbering lam) this

lemma young_one_one {n : ℕ} (lam : Partition n n) : youngRightOperator lam 1 1 = 1 := by
  have h1r : (1 : Equiv.Perm (Fin n)) ∈ rowPermutations lam := by simp [rowPermutations]
  have h1c : (1 : Equiv.Perm (Fin n)) ∈ columnPermutations lam := by simp [columnPermutations]
  unfold youngRightOperator
  rw [Matrix.of_apply, Finset.sum_eq_single_of_mem 1 h1r]
  · rw [Finset.sum_eq_single_of_mem 1 h1c]
    · simp
    · intro b hb hne
      rw [if_neg]
      intro h
      exact hne (rowcol_trivial lam 1 b h1r hb h)
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    have hb1 := rowcol_trivial lam a b ha hb h
    subst hb1
    apply hne
    simpa using h.symm

lemma finrank_pos {n : ℕ} (lam : Partition n n) :
    0 < Module.finrank ℂ (spechtSpace lam) := by
  apply Nat.pos_of_ne_zero
  intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  let v := Matrix.toEuclideanLin (youngRightOperator lam)
    (EuclideanSpace.single (1 : Equiv.Perm (Fin n)) (1 : ℂ))
  have hv : v ∈ spechtSpace lam := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hv
  have h1 : v (1 : Equiv.Perm (Fin n)) = 1 := by
    simp only [v, Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, young_one_one]
  rw [hv] at h1
  simp at h1

end MixedCloning.Optimal.SF

namespace MixedCloning.Optimal.SF
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Schur

theorem main (n : ℕ) (lam : QAlgorithms.Schur.Partition n n) :
    Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam) = spechtDim lam.val := by
  have h := ie_identity lam
  rw [lhs_eval] at h
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [← Finset.sum_filter, Finset.sum_const, rhs_count, nsmul_eq_mul] at h
  have hf : (Module.finrank ℂ (spechtSpace lam) : ℂ) ≠ 0 := by
    exact_mod_cast (finrank_pos lam).ne'
  have h2 : (Module.finrank ℂ (spechtSpace lam) : ℂ) * (Module.finrank ℂ (spechtSpace lam) : ℂ)
      = (spechtDim lam.val : ℂ) * (Module.finrank ℂ (spechtSpace lam) : ℂ) := by
    rw [← h]; ring
  exact_mod_cast mul_right_cancel₀ hf h2

end MixedCloning.Optimal.SF


open MixedCloning.Optimal in
theorem solution (n : ℕ) (lam : QAlgorithms.Schur.Partition n n) :
    Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam) = spechtDim lam.val :=
  MixedCloning.Optimal.SF.main n lam
