-- Prove2me | solution 1 for GlobalTheory.GLq.Model.toG_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:10:13.059948+00:00
-- url     : https://prove2.me/submissions/d345f4c0-205f-4814-9249-096075fc33b8

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}
namespace GlobalTheory.GLq.Model
theorem _root_.solution {n : ℕ} (x : Gn g n) : toG (x : Mt g n) = x := by
  rw [toG, dif_pos x.isUnit]
  exact Units.ext (IsUnit.unit_spec _)
end GlobalTheory.GLq.Model
