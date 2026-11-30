-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.toReal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:04:33.946515+00:00
-- url     : https://prove2.me/submissions/68f010cc-ba45-4558-a836-a23d2f1b1b53

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
open scoped TensorProduct
open NumberField
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) : Function.Injective D.toReal := by
  haveI := D.freeLa
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (fun a b h => by
    simpa using h)
end Datum
end GlobalTheory.UPel.HT
