-- Prove2me | Theorems.hex_43.hex_9d.Thm_StrictBoundedRuns_hStar_iff_tauLogBound
-- name    : StrictBoundedRuns.hStar_iff_tauLogBound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:43:19.892965+00:00
-- url     : https://prove2.me/theorems/439d662c-a12d-535a-840d-706d56ee4b14
-- title:
--   The uniform exponent hypothesis $H^\ast$ is equivalent to a logarithmic bound on $\tau$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the word clock $\mathrm{wordClock}$, $\tau$, $H^\ast$ and the bound `TauLogBound` of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsTau`.
--
--   **Theorem.** $H^\ast$ holds if and only if there is $C>0$ such that $\tau(x)\le\lfloor C\log_2 x\rfloor$ for every native $x\ge 2$. In words: a uniform bound $\mathrm{wordClock}(w)\le\log_2 x/\theta$ on nonempty successful words is the same as a logarithmic bound on the supremum of the clocks of all successful words from a native start.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunRed.lean, sha256 6502e58dffb95d08ab9c6615404fd8e760c96f2901c3fddc613fe0c69c5c7551 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem hStar_iff_tauLogBound.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_44.hex_88.Def_collatzStrictBoundedRunsTau

namespace StrictBoundedRuns

theorem hStar_iff_tauLogBound :
    HStar ↔ TauLogBound := by sorry

end StrictBoundedRuns
