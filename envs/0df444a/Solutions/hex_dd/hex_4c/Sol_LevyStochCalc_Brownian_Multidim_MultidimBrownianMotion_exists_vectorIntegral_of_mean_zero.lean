-- Prove2me | solution 1 for LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.exists_vectorIntegral_of_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:46:05.466136+00:00
-- url     : https://prove2.me/submissions/c53ad631-d4b2-4575-a01e-72b11acf1ae2

import Definitions.hex_94.hex_37.Def_LevyStochCalc_Brownian_PRPMultidimRange_F000
import Theorems.hex_a7.hex_df.Thm_LevyStochCalc_Brownian_Ito_isClosed_itoRange
import Theorems.hex_86.hex_a5.Thm_LevyStochCalc_Brownian_Multidim_MultidimBrownianMotion_aestronglyMeasurable_vectorIntegral
import Theorems.hex_79.hex_2a.Thm_LevyStochCalc_Brownian_Multidim_MultidimBrownianMotion_orthogonalFamily_itoRange
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion
open LevyStochCalc.Brownian.Ito
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
section Range
variable (W : MultidimBrownianMotion P d) {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
  (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ)
theorem _root_.solution (hT : 0 < T)
    (hsep : ∀ r : Ω → ℝ, MemLp r 2 P → AEStronglyMeasurable[ℱ T] r P →
      (∫ ω, r ω ∂P = 0) →
      (∀ (i : Fin d) (G : HorizonIntegrand P ℱ T),
        ∫ ω, r ω * G.integral (W.W i) (hcoord i) ω ∂P = 0) →
      r =ᵐ[P] 0)
    {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P)
    (hZm : AEStronglyMeasurable[ℱ T] Z P) (hZ0 : ∫ ω, Z ω ∂P = 0) :
    ∃ G : ∀ _ : Fin d, HorizonIntegrand P ℱ T, Z =ᵐ[P] vectorIntegral W hcoord G := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set V : Fin d → Submodule ℝ (Lp ℝ 2 P) := fun i =>
    itoRange (W.W i) (hcoord i) hT with hVdef
  haveI hcl : IsClosed ((⨆ i, V i : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) :=
    isClosed_iSup_itoRange W hcoord hT
  haveI : CompleteSpace (⨆ i, V i : Submodule ℝ (Lp ℝ 2 P)) := hcl.completeSpace_coe
  haveI : ∀ i : Fin d, CompleteSpace (V i) := fun i =>
    (isClosed_itoRange (W.W i) (hcoord i) hT).completeSpace_coe
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (⨆ i, V i : Submodule ℝ (Lp ℝ 2 P)).exists_add_mem_mem_orthogonal (hZ2.toLp Z)
  have hproj : ∑ i, (V i).starProjection y = y :=
    (orthogonalFamily_itoRange W hcoord hT).sum_projection_of_mem_iSup y hy
  have hcomp : ∀ i : Fin d, ∃ G : HorizonIntegrand P ℱ T,
      (((V i).starProjection y : Lp ℝ 2 P) : Ω → ℝ)
        =ᵐ[P] G.integral (W.W i) (hcoord i) :=
    fun i => (V i).starProjection_apply_mem y
  choose G hG using hcomp
  have hyfun : (y : Ω → ℝ) =ᵐ[P] vectorIntegral W hcoord G := by
    have hsumfun : ((∑ i, (V i).starProjection y : Lp ℝ 2 P) : Ω → ℝ)
        =ᵐ[P] fun ω => ∑ i : Fin d, (((V i).starProjection y : Lp ℝ 2 P) : Ω → ℝ) ω :=
      MeasureTheory.Lp.coeFn_fun_finsetSum _ _
    rw [← hproj]
    filter_upwards [hsumfun, Filter.eventually_all.2 (fun i : Fin d => hG i)] with ω e1 e2
    rw [e1, vectorIntegral]
    exact Finset.sum_congr rfl fun i _ => e2 i
  have hsplit : Z =ᵐ[P] fun ω => vectorIntegral W hcoord G ω + (z : Ω → ℝ) ω := by
    filter_upwards [hZ2.coeFn_toLp, Lp.coeFn_add y z, hyfun] with ω e1 e2 e3
    rw [← e1, hyz, e2, Pi.add_apply, e3]
  have hzmem : MemLp (z : Ω → ℝ) 2 P := Lp.memLp z
  have hzmeas : AEStronglyMeasurable[ℱ T] (z : Ω → ℝ) P := by
    have hd : (z : Ω → ℝ) =ᵐ[P] fun ω => Z ω - vectorIntegral W hcoord G ω := by
      filter_upwards [hsplit] with ω e1
      rw [e1]; ring
    exact (hZm.sub (aestronglyMeasurable_vectorIntegral W hcoord G)).congr hd.symm
  have hyint : Integrable (vectorIntegral W hcoord G) P :=
    (memLp_vectorIntegral W hcoord G).integrable (by norm_num)
  have hzint : Integrable (z : Ω → ℝ) P := hzmem.integrable (by norm_num)
  have hzmean : ∫ ω, (z : Ω → ℝ) ω ∂P = 0 := by
    have hone := integral_congr_ae (μ := P) hsplit
    rw [integral_add hyint hzint, integral_vectorIntegral_eq_zero W hcoord hT.le G,
      zero_add] at hone
    rw [← hone, hZ0]
  have hzperp : ∀ (i : Fin d) (K : HorizonIntegrand P ℱ T),
      ∫ ω, (z : Ω → ℝ) ω * K.integral (W.W i) (hcoord i) ω ∂P = 0 := by
    intro i K
    have hmem : (HorizonIntegrand.memLp (W.W i) (hcoord i) K).toLp
        (K.integral (W.W i) (hcoord i))
        ∈ (⨆ i, V i : Submodule ℝ (Lp ℝ 2 P)) :=
      Submodule.mem_iSup_of_mem i ⟨K, MemLp.coeFn_toLp _⟩
    have hinner := (Submodule.mem_orthogonal _ z).mp hz _ hmem
    rw [MeasureTheory.L2.inner_def] at hinner
    rw [← hinner]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp
      (HorizonIntegrand.memLp (W.W i) (hcoord i) K)] with ω e1
    rw [RCLike.inner_apply, e1]
    simp
  have hzzero := hsep (z : Ω → ℝ) hzmem hzmeas hzmean hzperp
  refine ⟨G, ?_⟩
  filter_upwards [hsplit, hzzero] with ω e1 e2
  rw [e1, e2]
  simp
end Range
end LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion
