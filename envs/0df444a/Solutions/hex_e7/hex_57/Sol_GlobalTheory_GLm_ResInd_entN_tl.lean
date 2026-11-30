-- Prove2me | solution 1 for GlobalTheory.GLm.ResInd.entN_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:57:05.798049+00:00
-- url     : https://prove2.me/submissions/54dcd4ba-31e3-472d-bcc3-f6cb38965271

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution {k n : ℕ} (M : Mt g n) {a b : ℕ} (ha : a < k) (hb : b < k) :
    entN (tl k M) a b = entN M a b := by
  show (if hh : a < k ∧ b < k then tl k M ⟨a, hh.1⟩ ⟨b, hh.2⟩ else 0) = _
  rw [dif_pos ⟨ha, hb⟩]
  rfl
end GlobalTheory.GLm.ResInd
