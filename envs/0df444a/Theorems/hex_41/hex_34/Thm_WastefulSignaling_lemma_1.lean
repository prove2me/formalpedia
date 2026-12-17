-- Prove2me | Theorems.hex_41.hex_34.Thm_WastefulSignaling_lemma_1
-- name    : WastefulSignaling.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:44.494567+00:00
-- url     : https://prove2.me/theorems/413446e3-7f2b-537a-8a92-c71f23f5a152
-- title:
--   P_{J,m−1}/P_{J,m} is nondecreasing on (0,1]
-- statement:
--   For independent opponent types with CDFs $F_j$ ($j\in J$) as in Section 5 and $1\le m\le|J|$, the map $\theta\mapsto P_{J,m-1}(\theta)/P_{J,m}(\theta)$ is nondecreasing on $(0,1]$.
--
--   Differences from the source:
--   - reading: increasing in θ on (0, 1] → MonotoneOn (weakly increasing) on (0, 1]; reason: the proof shows P_{J,m−1}(θ′)/P_{J,m}(θ′) ≥ P_{J,m−1}(θ)/P_{J,m}(θ) (p. 24), and for m = 1 the ratio is identically 0 ('trivially true'), so only the weak reading holds
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Lemma 1, p. 24 (PDF p. 25)

import Mathlib
import Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament

open Set

namespace WastefulSignaling

/-- **Lemma 1** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Lemma 1,
p. 24 (PDF p. 25)). For any opponent set `J` and prizes `m ∈ {1, …, |J|}`, the ratio
`P_{J,m−1}(θ)/P_{J,m}(θ)` is increasing in `θ` on `(0, 1]`.

**Formalization Note.** Opponents `j ∈ J` have independent types with CDFs `F_j` as in Section 5
(`IsTypeCDF`). "Increasing" is weak (`MonotoneOn`): the proof shows
`P_{J,m−1}(θ')/P_{J,m}(θ') ≥ P_{J,m−1}(θ)/P_{J,m}(θ)` for `θ < θ'` (p. 24), and for `m = 1` the
ratio is identically `0` (`P_{J,0} = 0`), which is only weakly increasing. `m − 1` is natural
subtraction with `1 ≤ m`. -/
theorem lemma_1 (J : Finset ℕ) (F f : ℕ → ℝ → ℝ) (hF : ∀ j ∈ J, IsTypeCDF (F j) (f j))
    (m : ℕ) (hm1 : 1 ≤ m) (hmJ : m ≤ J.card) :
    MonotoneOn (fun θ => winProb J (m - 1) F θ / winProb J m F θ) (Ioc 0 1) := by sorry

end WastefulSignaling
