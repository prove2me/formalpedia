-- Prove2me | solution 1 for V7.Stage1E03.Program.runFuel_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:40:20.81199+00:00
-- url     : https://prove2.me/submissions/dd555633-a7a6-4173-ab1f-4f8c0fcb904d

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable
namespace V7.Stage1E03
namespace Program
theorem _root_.solution (oracle : PairOracle d)
    (initial : ℝ → ℝ → CachedPair d → PackedProgram d) (fuel : ℕ)
    (program : Program d fuel)
    (history : List (Observation d)) :
    (programTrial initial).runFuel oracle (fuel + 1)
        ⟨fuel, program⟩ history = some (Program.eval oracle fuel program history) := by
  induction fuel generalizing history with
  | zero =>
      cases program with
      | finish guards outcome => rfl
  | succ fuel ih =>
      cases program with
      | finish guards outcome => rfl
      | query point next =>
          rw [show fuel + 1 + 1 = Nat.succ (fuel + 1) by omega]
          change (programTrial initial).runFuel oracle (fuel + 1)
            ⟨fuel, next (oracle.observe point)⟩
              (history ++ [oracle.observe point]) = _
          exact ih (next (oracle.observe point))
            (history ++ [oracle.observe point])
end Program
end V7.Stage1E03
