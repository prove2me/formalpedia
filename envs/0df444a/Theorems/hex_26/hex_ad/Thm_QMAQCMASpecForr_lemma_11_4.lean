-- Prove2me | Theorems.hex_26.hex_ad.Thm_QMAQCMASpecForr_lemma_11_4
-- name    : QMAQCMASpecForr.lemma_11_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:10.283219+00:00
-- url     : https://prove2.me/theorems/26ada7e4-9dd1-5468-862a-b9950d2a8e45
-- title:
--   Lemma 11.4 (p. 55): single hopping twice applies γ_y^(S)
-- statement:
--   For all $y\in\{0,1\}^n$ and $s_1,\dots,s_\ell$: $\tilde G_y^2\,\hat a^\dagger_{s_1}\cdots\hat a^\dagger_{s_\ell}|\mathrm{vac}\rangle=\gamma^{(S)}_y\,\hat a^\dagger_{s_1}\cdots\hat a^\dagger_{s_\ell}|\mathrm{vac}\rangle$ (103).
--
--   Differences from the source:
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 11.4, p. 55

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 11.4 (Single hopping twice applies `γ^{(S)}_y`)** (arXiv:2511.09551v2, p. 55). For all
`y ∈ {0,1}^n`, `G̃²_y â†_{s₁} ⋯ â†_{s_ℓ}|vac⟩ = γ^{(S)}_y â†_{s₁} ⋯ â†_{s_ℓ}|vac⟩` (103). -/
theorem lemma_11_4 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Gt2 (ℓ := ℓ) y *ᵥ createPos ℓ s = (gammaS s y : ℂ) • createPos ℓ s := by sorry

end QMAQCMASpecForr
