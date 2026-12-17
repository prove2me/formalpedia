-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.lemma3_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T09:38:24.936243+00:00
-- url     : https://prove2.me/submissions/5554ed60-6bed-4281-b4df-3250993327b0

import Theorems.hex_6f.hex_03.Thm_QAlgorithms_Papers_Independent_Next46_P16_lemma3_2
import Theorems.hex_48.hex_52.Thm_QAlgorithms_Papers_Independent_Next46_P16_theorem3_12
import Theorems.hex_e1.hex_b4.Thm_QAlgorithms_Papers_Independent_Next46_P16_proposition3_15
import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass)
open scoped ENNReal ComplexConjugate
namespace NuclearSchwartz
variable {n : ℕ}

lemma sum_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {e : ι → H} (he : Orthonormal ℂ e) (s : Finset ι) (L : H →L[ℂ] ℂ) :
    ∑ i ∈ s, ‖L (e i)‖^2 ≤ ‖L‖^2 := by
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective L
  rw [LinearIsometryEquiv.norm_map]
  exact le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ =>
    congrArg (fun z : ℝ => z^2) (norm_inner_symm (𝕜:=ℂ) w (e i))))) (he.sum_inner_products_le w)

lemma eval_bound (U : CanonicalHilbert n →L[ℂ] Schwartz n) (m : ℕ) :
    ∃ C : ℝ, ∀ x : Configuration n, ∀ {ι : Type} (e : ι → CanonicalHilbert n),
      Orthonormal ℂ e → ∀ s : Finset ι,
      ∑ i ∈ s, ‖U (e i) x‖^2 ≤ C^2 * ((1 + ‖x‖) ^ (m*2))⁻¹ := by
  let B := (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Configuration n) ℂ).comp U
  let D (x : Configuration n) : CanonicalHilbert n →L[ℂ] ℂ :=
    { toFun := fun v => U v x
      map_add' := by intro v w; rw [map_add]; rfl
      map_smul' := by intro c v; rw [map_smul]; rfl
      cont := by
        change Continuous (fun v => B v x)
        exact (continuous_eval_const x).comp B.continuous }
  let L (x : Configuration n) := ((1+‖x‖)^m : ℝ) • D x
  have hL (x : Configuration n) (v : CanonicalHilbert n) :
      ‖L x v‖ = (1+‖x‖)^m * ‖U v x‖ := by
    change ‖((1+‖x‖)^m : ℝ) • (U v x)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have bound (v : CanonicalHilbert n) : ∃ C, ∀ x, ‖L x v‖ ≤ C := by
    refine ⟨2 ^ m * (Finset.Iic (m,0)).sup (fun k => SchwartzMap.seminorm ℂ k.1 k.2) (U v),?_⟩
    intro x
    rw [hL]
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜:=ℂ) (m:=(m,0)) (k:=m) (n:=0) le_rfl le_rfl (U v) x
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=L) bound
  refine ⟨C,fun x ι e he s => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),pow_mul, mul_comm, Finset.mul_sum]
  have hs := (sum_sq he s (L x)).trans (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
  simpa only [hL,mul_pow] using hs
lemma hs {ι : Type} {e : ι → CanonicalHilbert n} (he : Orthonormal ℂ e)
    (T : CanonicalOperator n) (U : CanonicalHilbert n →L[ℂ] Schwartz n)
    (hu : ∀ v, schwartzToHilbert (U v) = T v) :
    Summable (fun i => ‖T (e i)‖^2) := by
  let m := Module.finrank ℝ (Configuration n) + 1
  obtain ⟨C,hC⟩ := eval_bound U m
  let g (x : Configuration n) := C^2 * ((1+‖x‖)^(m*2))⁻¹
  have hg : Integrable g volume := by
    have hm : (Module.finrank ℝ (Configuration n) : ℝ) < ↑(m*2 : ℕ) := by
      exact_mod_cast (show Module.finrank ℝ (Configuration n) < m * 2 by unfold m; omega)
    apply ((integrable_one_add_norm (μ := volume) hm).const_mul (C^2)).congr
    filter_upwards with x
    unfold g
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hi (i : ι) : Integrable (fun x => ‖U (e i) x‖ ^ 2) volume := by
    have h := (U (e i)).memLp 2 (volume : Measure (Configuration n))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have eq (i : ι) : ‖T (e i)‖^2 = ∫ x, ‖U (e i) x‖ ^ 2 := by
    rw [← hu,schwartzToHilbert,SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← one_div,← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  apply summable_of_sum_le (c:=∫ x, g x) (fun i => sq_nonneg _)
  intro s
  simp_rw [eq]
  rw [← integral_finsetSum s (fun i _ => hi i)]
  exact integral_mono (integrable_finsetSum s (fun i _ => hi i)) hg (fun x => hC x e he s)
end NuclearSchwartz
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass)
open scoped ENNReal ComplexConjugate
namespace NuclearSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma polar (T A : H →L[ℂ] H) (h : ∀ x, ‖T x‖ = ‖A x‖) :
    ∃ C : H →L[ℂ] H, ∀ x, C (A x) = T x := by
  let K := (LinearMap.range A.toLinearMap).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e := A.toLinearMap.codRestrict K (fun x => Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    change DenseRange (Set.inclusion (show Set.range A ⊆ closure (Set.range A) from subset_closure) ∘ Set.rangeFactorization A)
    exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  let D := T.toLinearMap.extendOfNorm e
  refine ⟨D.comp K.orthogonalProjectionOnto,fun x => ?_⟩
  change D (K.orthogonalProjectionOnto (e x : H)) = T x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfNorm_eq (f:=T.toLinearMap) hd
    ⟨1,fun y => by rw [one_mul]; exact (h y).le⟩ x

omit [CompleteSpace H] in
lemma reindex {ι : Type} (T : H →L[ℂ] H) (u v : ι → H)
    (hs : Summable (fun i => ‖u i‖ * ‖v i‖))
    (ht : ∀ x, T x = ∑' i, inner ℂ (v i) x • u i) : IsTraceClass T := by
  classical
  let S := Function.support (fun i => ‖u i‖ * ‖v i‖)
  have : Countable S := hs.countable_support.to_subtype
  obtain ⟨f,hf⟩ := exists_injective_nat S
  let w (g : ι → H) := Function.extend f (fun i : S => g i) (fun _ => 0)
  have eq (g : ι → H) (i : S) : w g (f i) = g i := hf.extend_apply _ _ i
  have out (g : ι → H) (i : ℕ) (hi : i ∉ Set.range f) : w g i = 0 :=
    Function.extend_apply' _ _ _ hi
  refine ⟨w u,w v,?_,?_⟩
  · apply (hf.summable_iff (fun i hi => by simp [out u i hi])).mp
    simpa only [Function.comp_def,eq] using hs.subtype (fun i => i ∈ S)
  intro x
  rw [ht, ← hf.tsum_eq (f:=fun i => inner ℂ (w v i) x • w u i) (by
    intro i hi; by_contra hh; exact hi (by simp [out u i hh]))]
  simp only [eq]
  symm
  apply tsum_subtype_eq_of_support_subset (s:=S) (f:=fun i => inner ℂ (v i) x • u i)
  intro i hi
  change ‖u i‖ * ‖v i‖ ≠ 0
  intro h
  rcases mul_eq_zero.mp h with h|h <;> exact hi (by simp [norm_eq_zero.mp h])
end NuclearSchwartz
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass)
open NuclearSchwartz
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus

theorem solution (n : ℕ) (hn : 0 < n) (T : CanonicalOperator n)
    (hT : IsSchwartzOperator T) : IsTraceClass T := by
  let P := T.adjoint.comp T
  have hp : P.IsPositive := T.isPositive_adjoint_comp_self
  have char := (theorem3_12 n hn).1
  have ht := ((char T).mp hT).2
  have hP : IsSchwartzOperator P := by
    apply (char P).mpr
    rw [hp.isSelfAdjoint.adjoint_eq]
    exact ⟨fun x => ht (T x),fun x => ht (T x)⟩
  let A := CFC.sqrt P
  have ha : A.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive A).mp (CFC.sqrt_nonneg P)
  have hA : IsSchwartzOperator A := proposition3_15 n hn P hP hp
  let R := CFC.sqrt A
  have hr : R.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg A)
  have hR : IsSchwartzOperator R := proposition3_15 n hn A hA ha
  have hsq : A * A = P := CFC.sqrt_mul_sqrt_self P ((ContinuousLinearMap.nonneg_iff_isPositive P).mpr hp)
  have hsq' : R * R = A := CFC.sqrt_mul_sqrt_self A ((ContinuousLinearMap.nonneg_iff_isPositive A).mpr ha)
  have normEq (x : CanonicalHilbert n) : ‖T x‖ = ‖A x‖ := by
    have e : inner ℂ (T x) (T x) = inner ℂ (A x) (A x) := by
      rw [← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.adjoint_inner_left A,
        ha.isSelfAdjoint.adjoint_eq]
      change inner ℂ (P x) x = inner ℂ ((A * A) x) x
      rw [hsq]
    have h := congrArg norm e
    simp [inner_self_eq_norm_sq_to_K] at h
    nlinarith [norm_nonneg (T x),norm_nonneg (A x)]
  obtain ⟨C,hC⟩ := polar T A normEq
  obtain ⟨U,hu⟩ := lemma3_2 n hn R (fun a b => hR a 0 b 0)
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ (CanonicalHilbert n)
  refine reindex T (fun i => C (R (b i))) (fun i => R (b i)) ?_ ?_
  · have h := (hs b.orthonormal R U hu).mul_left ‖C‖
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ h
    intro i
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (C.le_opNorm _) (norm_nonneg _)
  intro x
  have e : (C.comp R) (R x) = T x := by
    change C ((R * R) x) = _
    rw [hsq',hC]
  rw [← e]
  apply Eq.symm
  apply HasSum.tsum_eq
  refine ((C.comp R).hasSum (b.hasSum_repr (R x))).congr_fun ?_
  intro i
  rw [map_smul,HilbertBasis.repr_apply_apply,← ContinuousLinearMap.adjoint_inner_left R,
    hr.isSelfAdjoint.adjoint_eq]
  rfl

end
