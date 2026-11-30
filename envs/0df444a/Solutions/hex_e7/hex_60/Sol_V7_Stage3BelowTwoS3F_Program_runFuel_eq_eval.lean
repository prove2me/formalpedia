-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.Program.runFuel_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:19:59.686703+00:00
-- url     : https://prove2.me/submissions/7740e01b-b0d6-43a7-8ce1-7dd96ec8e5fe

import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.machinePropDecidable
namespace V7.Stage3BelowTwoS3F
namespace Program
theorem _root_.solution (oracle : PairOracle d)
    (initial : ℝ → ℝ → CachedPair d → PackedProgram d) (fuel : ℕ)
    (program : Program d fuel) (history : List (Observation d)) :
    (programTrial initial).runFuel oracle (fuel + 1) ⟨fuel, program⟩ history =
      some (Program.eval oracle fuel program history) := by
  induction fuel generalizing history with
  | zero => cases program <;> rfl
  | succ fuel ih =>
      cases program with
      | finish guards outcome => rfl
      | query point next =>
          rw [show fuel + 1 + 1 = Nat.succ (fuel + 1) by omega]
          change (programTrial initial).runFuel oracle (fuel + 1)
            ⟨fuel, next (oracle.observe point)⟩
              (history ++ [oracle.observe point]) = _
          exact ih (next (oracle.observe point)) (history ++ [oracle.observe point])
end Program
end V7.Stage3BelowTwoS3F
