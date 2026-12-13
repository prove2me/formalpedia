-- Prove2me | Theorems.hex_24.hex_d6.Thm_ElliottHalberstam_sum_range_eq_dft
-- name    : ElliottHalberstam.sum_range_eq_dft
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:38:33.190253+00:00
-- url     : https://prove2.me/theorems/24d68067-4266-546c-9233-477a96279a9b
-- title:
--   A partial sum written via additive twists of the full sum
-- statement:
--   For $v : \mathbb{N} \to \mathbb{C}$ and $K < P$,
--   $$\sum_{k=0}^{K} v_k = \sum_{t \in \mathbb{Z}/P} \frac{1}{P}\Big(\sum_{j=0}^{K} e\Big(-\frac{tj}{P}\Big)\Big)\sum_{k=0}^{P-1} v_k\, e\Big(\frac{tk}{P}\Big),$$
--   where $e(t/P)$ is the standard additive character of $\mathbb{Z}/P$.
--
--   _Role:_ decouples a truncated sum into complete twisted sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L54-L83

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.sum_range_eq_dft (v : ℕ → ℂ) {K : ℕ} (hK : K < P) :
    ∑ k ∈ range (K + 1), v k =
      ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
        ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) := by sorry
