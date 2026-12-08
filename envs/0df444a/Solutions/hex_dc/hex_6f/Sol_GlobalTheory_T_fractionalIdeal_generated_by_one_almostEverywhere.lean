-- Prove2me | solution 1 for GlobalTheory.T.fractionalIdeal_generated_by_one_almostEverywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:27.756773+00:00
-- url     : https://prove2.me/submissions/f7d3a38e-9227-444d-8350-a8b4cd2710d4

import Mathlib
import Definitions.hex_a8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhere
import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_75.hex_83.Thm_GlobalTheory_IdeleGen_aeGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions IsDedekindDomain NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E), I ≠ 0 → ∃ S : Finset (HeightOneSpectrum (𝓞 D.host.F)), ∀ v ∉ S, ∃ c : 𝓞 D.host.F, c ∉ v.asIdeal ∧ ((c : D.host.F) : D.host.E) ∈ I ∧ ∀ b ∈ I, ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) * b = (o : D.host.E) := by
  first | exact @GlobalTheory.IdeleGen.aeGen | exact GlobalTheory.IdeleGen.aeGen | (intros; apply GlobalTheory.IdeleGen.aeGen <;> assumption)
end _root_.GlobalTheory.T
