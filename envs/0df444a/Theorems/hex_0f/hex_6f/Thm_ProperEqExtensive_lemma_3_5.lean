-- Prove2me | Theorems.hex_0f.hex_6f.Thm_ProperEqExtensive_lemma_3_5
-- name    : ProperEqExtensive.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:57.334675+00:00
-- url     : https://prove2.me/theorems/0f6f951c-90a0-577b-9905-65df8435cd15
-- title:
--   Lemma 3.5 — a solvable Partition instance forces y* ≥ 1 − ε
-- statement:
--   In the Partition game, let $\varepsilon>0$ and let $\pi$ be an $\varepsilon$-proper equilibrium of the two-player game whose pure strategies are the vertices of $X$ and $\{0,1\}$, with expected points $(t^*,z^*)$ and $y^*$. If $w$ has a Partition solution, then $y^*\ge1-\varepsilon$.
--
--   Differences from the source:
--   - reading: (t*, z*, y*) an ε-proper equilibrium → the expected points of a fully mixed ε-proper equilibrium π of the represented normal-form game (pure strategies: vertices V0 of X and {0,1}); reason: polytope-game equilibria are expectations of normal-form equilibria (§2.1)
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 3.5, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 3.5, p. 9 (PDF 11): in the Partition game, if the Partition
instance `w` has a solution, then every `ε`-proper equilibrium `(t*, z*, y*)` has
`y* ≥ 1 − ε`. -/
theorem lemma_3_5 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (ε : ℝ) (hε : 0 < ε) (π : ∀ i, ↥((partGame w V0).V i) → ℝ)
    (hπ : (partGame w V0).toNF.IsEpsProperEq ε π) (hsol : HasPartition w) :
    1 - ε ≤ partY ((partGame w V0).expect π) := by sorry

end ProperEqExtensive
