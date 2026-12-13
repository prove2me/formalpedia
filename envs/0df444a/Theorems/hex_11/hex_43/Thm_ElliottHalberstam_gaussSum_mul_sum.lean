-- Prove2me | Theorems.hex_11.hex_43.Thm_ElliottHalberstam_gaussSum_mul_sum
-- name    : ElliottHalberstam.gaussSum_mul_sum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:35:52.898147+00:00
-- url     : https://prove2.me/theorems/114321d1-7cba-5fd4-bc27-95aef4b1baf1
-- title:
--   Gauss sum expansion of a twisted character sum
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $q$, and let $a_n \in \mathbb{C}$, $c_n \in \mathbb{Z}/q\mathbb{Z}$ for $n$ in a finite set $t$. Then
--   $$\tau(\chi)\sum_{n \in t} a_n\, \chi^{-1}(-c_n) = \sum_{j \in \mathbb{Z}/q} \chi(j) \sum_{n \in t} a_n\, e\Big(-\frac{j c_n}{q}\Big),$$
--   where $\tau(\chi)$ is the Gauss sum and $e(x) = e^{2\pi i x}$.
--
--   _Role:_ expresses character sums through additive exponential sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L176-L191

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.gaussSum_mul_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {κ : Type*}
    (t : Finset κ) (a : κ → ℂ) (c : κ → ZMod q) :
    gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n)) =
      ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) := by sorry
