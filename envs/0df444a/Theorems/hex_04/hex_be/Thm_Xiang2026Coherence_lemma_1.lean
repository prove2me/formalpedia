-- Prove2me | Theorems.hex_04.hex_be.Thm_Xiang2026Coherence_lemma_1
-- name    : Xiang2026Coherence.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:00:58.357921+00:00
-- url     : https://prove2.me/theorems/04be3f00-6ef2-5c71-9f60-38ce2a56a105
-- title:
--   Lemma 1: a multiaffine function attains its max and min on the box at vertices
-- statement:
--   If h is affine in each coordinate, then for every point of [-1,1]^ι there are ±1 vertices v, w with h(w) ≤ h(x) ≤ h(v).
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Lemma 1

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem lemma_1 {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → ℝ) → ℝ)
    (hh : IsMultiaffine h) (x : ι → ℝ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    (∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧ h x ≤ h v) ∧
      (∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧ h v ≤ h x) := by
  sorry

end Xiang2026Coherence
