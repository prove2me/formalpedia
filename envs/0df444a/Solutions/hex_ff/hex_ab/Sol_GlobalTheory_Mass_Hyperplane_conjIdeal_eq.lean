-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.conjIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:50:28.064109+00:00
-- url     : https://prove2.me/submissions/0ef94d4b-c5fd-47e9-a20f-020ba5b592e0

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_Mass_Hyperplane_cj_coe
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_Mass_Hyperplane_cj_cj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution (P : Ideal (𝓞 K)) : conjIdeal (K := K) P = P.comap (cj K) := by
  apply le_antisymm
  · rw [conjIdeal, Ideal.span_le]
    rintro r ⟨s, hs, hr⟩
    rw [← cj_coe] at hr
    rw [RingOfIntegers.coe_injective hr]
    change cj K (cj K s) ∈ P
    rwa [cj_cj]
  · intro r hr
    refine Ideal.subset_span ⟨cj K r, hr, ?_⟩
    rw [cj_coe, star_star]
end GlobalTheory.Mass.Hyperplane
