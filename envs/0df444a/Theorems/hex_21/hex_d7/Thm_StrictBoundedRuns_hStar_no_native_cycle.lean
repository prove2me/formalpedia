-- Prove2me | Theorems.hex_21.hex_d7.Thm_StrictBoundedRuns_hStar_no_native_cycle
-- name    : StrictBoundedRuns.hStar_no_native_cycle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:43:20.102162+00:00
-- url     : https://prove2.me/theorems/21d72f74-19cd-586e-9d43-51dc4a0c8c4c
-- title:
--   Under $H^\ast$ no nonempty successful word closes up at a native start
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the word clock $\mathrm{wordClock}$, $\tau$, $H^\ast$ and the bound `TauLogBound` of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsTau`.
--
--   **Theorem.** Assume $H^\ast$. Then there are no nonempty word $w$ and no $x$ with $x\equiv 9 \pmod{10}$ such that $w$ is successful from $x$ and the composite map of $w$ fixes $x$, $\mathrm{walk}(w,x)=x$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunRed.lean, sha256 6502e58dffb95d08ab9c6615404fd8e760c96f2901c3fddc613fe0c69c5c7551 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem hStar_no_native_cycle.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_44.hex_88.Def_collatzStrictBoundedRunsTau

namespace StrictBoundedRuns

theorem hStar_no_native_cycle (hH : HStar) :
    ¬ ∃ (w : List Letter) (x : ℕ),
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by sorry

end StrictBoundedRuns
