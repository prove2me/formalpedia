-- Prove2me | Theorems.hex_34.hex_5b.Thm_CityLPN_piling_up
-- name    : CityLPN.piling_up
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:57.096824+00:00
-- url     : https://prove2.me/theorems/345b8723-5c8d-599b-af4d-e662a9d7e914
-- title:
--   Piling-up lemma
-- statement:
--   Let $\iota$ be a finite index set and, for each $i \in \iota$, let $X_i : \Omega_i \to \mathbb{F}_2$ be a bit computed from its own uniform coins in a finite nonempty set $\Omega_i$ (so the $X_i$ are independent). Then $$\Pr\Bigl[\sum_{i} X_i = 1\Bigr] = \tfrac12\Bigl(1 - \prod_{i}\bigl(1 - 2\Pr[X_i = 1]\bigr)\Bigr).$$
-- source:
--   M. Matsui, Linear cryptanalysis method for DES cipher, EUROCRYPT 1993, https://doi.org/10.1007/3-540-48285-7_33 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Piling-up lemma** (cf. Matsui 1993). For independent bits `X i` (each a function of
its own uniform coins), `Pr[⊕ᵢ Xᵢ = 1] = (1 - ∏ᵢ (1 - 2 Pr[Xᵢ = 1])) / 2`. -/
theorem piling_up {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] (X : ∀ i, Ω i → ZMod 2) :
    prob (fun ω : ∀ i, Ω i => ∑ i, X i (ω i) = 1) =
      (1 - ∏ i, (1 - 2 * prob (fun c : Ω i => X i c = 1))) / 2 := by sorry

end CityLPN
