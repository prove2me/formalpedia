-- Prove2me | solution 1 for GlobalTheory.SymSqForm.diag_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:48.376692+00:00
-- url     : https://prove2.me/submissions/e870f16a-936a-4f93-8a33-fcfc1c8c6f30

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (d : Fin n → ℂ) (i : Fin n) : diagonal d *ᵥ e i = d i • e i := by
  ext a; simp [e, Pi.single_apply]
end GlobalTheory.SymSqForm
