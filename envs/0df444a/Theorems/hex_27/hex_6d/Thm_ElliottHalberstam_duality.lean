-- Prove2me | Theorems.hex_27.hex_6d.Thm_ElliottHalberstam_duality
-- name    : ElliottHalberstam.duality
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:33:40.946023+00:00
-- url     : https://prove2.me/theorems/276d0434-ee5f-544b-a1a4-7924ddd50118
-- title:
--   The duality principle for bilinear forms
-- statement:
--   Let $s, t$ be finite index sets, $c_{rn} \in \mathbb{C}$ and $D \ge 0$. If for every $b : s \to \mathbb{C}$
--   $$\sum_{n \in t}\Big|\sum_{r \in s} b_r c_{rn}\Big|^2 \le D \sum_{r \in s} |b_r|^2,$$
--   then for every $a : t \to \mathbb{C}$
--   $$\sum_{r \in s}\Big|\sum_{n \in t} a_n c_{rn}\Big|^2 \le D \sum_{n \in t} |a_n|^2 .$$
--
--   _Role:_ transfers the dual large sieve to the large sieve inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L221-L264

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.duality {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ r ∈ s, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ t, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ t, ‖a n‖ ^ 2 := by sorry
