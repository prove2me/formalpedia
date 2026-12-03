-- Prove2me | solution 1 for GlobalTheory.AinfCont.lattice_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:49.172688+00:00
-- url     : https://prove2.me/submissions/e404a918-fb2a-48d1-b176-333828860064

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter
open GlobalTheory GlobalTheory.AinfCont
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AinfCont
theorem _root_.solution {G Qp LL O : Type} [Group G] [TopologicalSpace G] [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    (T : LocLat G Qp LL O) (c : O) (hc : ∀ᶠ z in 𝓝 (0 : LL), ∃ o : O, z = algebraMap O LL (c * o)) :
    ∀ᶠ v in 𝓝 (0 : T.V), ∃ y ∈ T.L.T, v = c • y := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 T.L.fg
  have hsurj : Function.Surjective (Fintype.linearCombination LL s) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff, ← T.L.span, ← hs,
      Submodule.span_span_of_tower]
  have hopen := (IsModuleTopology.isOpenQuotientMap_of_surjective hsurj).isOpenMap
  have hU : {z : Fin n → LL | ∀ i, ∃ o : O, z i = algebraMap O LL (c * o)} ∈ 𝓝 0 :=
    Filter.eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : Fin n → LL)).eventually hc
  have h2 := hopen.image_mem_nhds hU
  rw [map_zero] at h2
  filter_upwards [h2] with v ⟨z, hz, hv⟩
  choose o ho using hz
  refine ⟨∑ i, o i • s i, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩
  · rw [← hv, Fintype.linearCombination_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ho, algebraMap_smul]
end GlobalTheory.AinfCont
