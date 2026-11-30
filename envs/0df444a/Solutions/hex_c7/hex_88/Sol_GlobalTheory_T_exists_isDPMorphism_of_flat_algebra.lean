-- Prove2me | solution 1 for GlobalTheory.T.exists_isDPMorphism_of_flat_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:09.247378+00:00
-- url     : https://prove2.me/submissions/c5b1e6e0-553f-4198-bda6-f54c8e61cfd7

import Mathlib
import Definitions.hex_ff.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebra
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_f8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebraStatement
import Theorems.hex_82.hex_b3.Thm_GlobalTheory_DPFlat_exists_isDPMorphism_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) (κ : DividedPowers I), ∃ δ : DividedPowers (I.map (algebraMap R A)), IsDPMorphism κ δ (algebraMap R A) := by
  first | exact @GlobalTheory.DPFlat.exists_isDPMorphism_of_flat | exact GlobalTheory.DPFlat.exists_isDPMorphism_of_flat | (intros; apply GlobalTheory.DPFlat.exists_isDPMorphism_of_flat <;> assumption)
end _root_.GlobalTheory.T
