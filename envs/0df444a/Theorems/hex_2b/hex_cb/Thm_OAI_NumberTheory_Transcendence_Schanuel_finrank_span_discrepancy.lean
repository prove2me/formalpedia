-- Prove2me | Theorems.hex_2b.hex_cb.Thm_OAI_NumberTheory_Transcendence_Schanuel_finrank_span_discrepancy
-- name    : OAI.NumberTheory.Transcendence.Schanuel.finrank_span_discrepancy
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:08:41.490083+00:00
-- url     : https://prove2.me/theorems/2bcbe957-9ca3-5a64-9193-ffaad98804a0
-- title:
--   Theorem 1.5 — the exponential discrepancies of a finite tuple span a space of dimension $\mathrm{rk}_{\mathbb{Q}}\, z$
-- statement:
--   OpenAI, p. 4: “**Theorem 1.5** (Differential independence). *For any finite complex tuple $z$, the complex span of the $w(z_j)$ has dimension $\mathrm{rk}_{\mathbb{Q}}\, z$.*”
--
--   The statement: for every finite index type `ι` and every family `z : ι → ℂ`, the dimension over $\mathbb{C}$ of the $\mathbb{C}$-span, inside $\Omega_{\mathbb{C}/\mathbb{Q}}$, of the discrepancies `discrepancy (z i)` of the bundle `Def_SchanuelDiscrepancy` equals the dimension over $\mathbb{Q}$ of the $\mathbb{Q}$-span of the numbers `z i`. Both are finite-dimensional, so neither `Module.finrank` is a junk value. The paper writes $\mathrm{rk}_{\mathbb{Q}} z$ for “the dimension of the rational span of the entries of a tuple $z$” (p. 1) and a tuple may have repeated or dependent entries, as here. The index type lives in `Type` (universe $0$).
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 4, Theorem 1.5 (rank form); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SchanuelDiscrepancies.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.CStarAlgebra.Classes
import Definitions.hex_a2.hex_e6.Def_SchanuelDiscrepancy

namespace OAI.NumberTheory.Transcendence.Schanuel

theorem finrank_span_discrepancy (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  sorry

end OAI.NumberTheory.Transcendence.Schanuel
