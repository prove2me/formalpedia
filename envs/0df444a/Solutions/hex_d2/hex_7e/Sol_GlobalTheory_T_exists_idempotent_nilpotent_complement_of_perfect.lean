-- Prove2me | solution 1 for GlobalTheory.T.exists_idempotent_nilpotent_complement_of_perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:32.429928+00:00
-- url     : https://prove2.me/submissions/bc5cd7f5-eb1f-4d0b-ab20-ce02e62deacf

import Mathlib
import Definitions.hex_ea.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotent
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotentStatement
import Theorems.hex_e9.hex_6e.Thm_GlobalTheory_PDivGroup_exists_perfect_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), ∃ e : G ⟶ G, e ≫ e = e ∧ (∀ (n : ℕ) (a : G.A n), IsNilpotent (a - e.app n a)) ∧ ∀ (n : ℕ) (a : G.A n), IsNilpotent (e.app n a) → e.app n a = 0 := by
  first | exact @GlobalTheory.PDivGroup.exists_perfect_idempotent | exact GlobalTheory.PDivGroup.exists_perfect_idempotent | (intros; apply GlobalTheory.PDivGroup.exists_perfect_idempotent <;> assumption)
end _root_.GlobalTheory.T
