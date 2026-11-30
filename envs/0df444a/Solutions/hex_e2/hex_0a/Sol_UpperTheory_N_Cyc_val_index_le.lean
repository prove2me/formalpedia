-- Prove2me | solution 1 for UpperTheory.N.Cyc.val_index_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:34:03.714971+00:00
-- url     : https://prove2.me/submissions/3ce2b05a-0a80-467b-a753-66aff52be717

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Theorems.hex_9a.hex_7f.Thm_UpperTheory_N_Cyc_finrank_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.Cyc
theorem _root_.solution {N : ℕ} (hN : 0 < N) (d : ℕ) :
    padicValNat l (Module.finrank ℚ_[l] ↥(Kc l (Nat.lcm l N) (lcm_pos hN)).1 / d) ≤ Nat.log l N + 1 := by
  have hp : l.Prime := Fact.out
  refine (padicValNat_le_nat_log _).trans ?_
  rw [← Nat.log_mul_base hp.one_lt hN.ne']
  refine Nat.log_mono_right ((Nat.div_le_self _ _).trans ((finrank_le _).trans ?_))
  rw [mul_comm]
  exact Nat.le_of_dvd (Nat.mul_pos hp.pos hN) (Nat.lcm_dvd_mul _ _)
end UpperTheory.N.Cyc
