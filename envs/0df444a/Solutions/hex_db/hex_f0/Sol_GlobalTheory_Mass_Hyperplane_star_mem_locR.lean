-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.star_mem_locR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:30.195153+00:00
-- url     : https://prove2.me/submissions/60946748-90f1-4a10-a4e2-a86c8030b3a8

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_Mass_Hyperplane_cj_coe
import Theorems.hex_72.hex_09.Thm_GlobalTheory_Mass_Hyperplane_cj_mem_hcompl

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
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsPrime) {x : K} (hx : x ∈ locR (K := K) P) :
    star x ∈ locR (K := K) P := by
  obtain ⟨s, hs, r, hr⟩ := mem_locR.1 hx
  exact mem_locR.2 ⟨cj K s, cj_mem_hcompl hP hs, cj K r, by rw [cj_coe, cj_coe, hr, star_mul']⟩
end GlobalTheory.Mass.Hyperplane
