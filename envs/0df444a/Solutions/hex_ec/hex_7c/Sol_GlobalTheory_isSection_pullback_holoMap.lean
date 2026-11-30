-- Prove2me | solution 1 for GlobalTheory.isSection_pullback_holoMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:20:31.557626+00:00
-- url     : https://prove2.me/submissions/6aa45af1-21ba-48c9-8e34-60f96c3185a7

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory
open Filter Topology ReciprocityTheory.AnForm.M.FinHolAtlas
namespace GlobalTheory
theorem _root_.solution : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ),
    IsSection A L s → IsSection B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) := by
  intro d n X Y _ _ A B μ hμ L s hs
  refine ⟨fun y j => ?_, fun y y' z hz => ?_⟩
  · intro t ht
    obtain ⟨k, hk⟩ := A.cover (μ ((B.chart j).symm t))
    have hO : IsOpen ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (μ ⁻¹' (A.chart k).source)) :=
      (B.chart j).isOpen_inter_preimage_symm ((A.chart k).open_source.preimage hμ.1)
    have htO : t ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' (μ ⁻¹' (A.chart k).source) :=
      ⟨ht.1, hk⟩
    have han : AnalyticAt ℂ (A.chart k ∘ μ ∘ (B.chart j).symm) t := hμ.2 j k t htO
    have hin : (A.chart k ∘ μ ∘ (B.chart j).symm) t ∈
        (A.chart k).target ∩ (A.chart k).symm ⁻¹' L.U (μ y) := by
      refine ⟨(A.chart k).map_source hk, ?_⟩
      simp only [Function.comp, Set.mem_preimage, (A.chart k).left_inv hk]
      exact ht.2
    refine ((hs.1 (μ y) k _ hin).comp han).congr ?_
    filter_upwards [hO.mem_nhds htO] with t' ht'
    show s (μ y) ((A.chart k).symm ((A.chart k) (μ ((B.chart j).symm t')))) =
      s (μ y) (μ ((B.chart j).symm t'))
    rw [(A.chart k).left_inv ht'.2]
  · exact hs.2 (μ y) (μ y') (μ z) ⟨hz.1, hz.2⟩
end GlobalTheory
