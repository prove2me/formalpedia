-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.rationalValues_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:26.188695+00:00
-- url     : https://prove2.me/submissions/2eeb5b19-e105-4a26-8f0b-b2ac3b2cb60f

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_d8.hex_51.Thm_GlobalTheory_Proof_PlaceExtensionValues_rationalValuesAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution : RationalValues ↔ PlaceRow :=
  ⟨fun H D G _ _ Pl0 T A Ks _ _ _ R F h1 h2 h3 h4 => (rationalValuesAt_iff R).1 (H D G Pl0 T A Ks R F h1 h2 h3 h4),
    fun H D G _ _ Pl0 T A Ks _ _ _ R F h1 h2 h3 h4 => (rationalValuesAt_iff R).2 (H D G Pl0 T A Ks R F h1 h2 h3 h4)⟩
end GlobalTheory.Proof.PlaceExtensionValues
