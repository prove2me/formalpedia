-- Prove2me | solution 1 for UpperTheory.N.LocNum.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:21:51.851141+00:00
-- url     : https://prove2.me/submissions/da144b43-5509-4c10-93be-795715c852a2

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Theorems.hex_74.hex_39.Thm_P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a
import Theorems.hex_45.hex_a0.Thm_UpperTheory_N_Cyc_GK_normal
import Theorems.hex_a3.hex_82.Thm_UpperTheory_N_Cyc_Ks_lcm
import Theorems.hex_e2.hex_0a.Thm_UpperTheory_N_Cyc_val_index_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.LocNum
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace UpperTheory.N.LocNum
theorem _root_.solution {l : ℕ} [Fact l.Prime] {N : ℕ} {K LL : FinExt l} (hC : Cyc N K LL) :
    ∃ K' : FinExt l, K.1 ≤ K'.1 ∧ Good K' (sN l N) LL ∧ Ks K' (sN l N) = K'.1 ∧ (GK K').Normal ∧
      padicValNat l (Module.finrank ℚ_[l] ↥K'.1 / Module.finrank ℚ_[l] ↥K.1) ≤ Nat.log l N + 1 :=
  ⟨Cyc.Kc l (Nat.lcm l N) (Cyc.lcm_pos hC.pos), hC.le, Cyc.good_lcm' hC.pos hC.lvl LL hC.coef, Cyc.Ks_lcm hC.pos,
    Cyc.GK_normal _, Cyc.val_index_le hC.pos _⟩
end UpperTheory.N.LocNum
