-- Prove2me | solution 1 for ProperEqExtensive.Sec3.properBRVert_strict_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:54:53.845273+00:00
-- url     : https://prove2.me/submissions/4101dffd-1ef9-4fcb-ae6c-db3f0104a223

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_strict_order' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : ε < 1) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      (∀ s ∈ V, ∀ s' ∈ V, ip u s < ip u s' → w s < w s') ∧
      (∀ s ∈ V, (∀ s' ∈ V, w s' ≤ w s) → ∀ s' ∈ V, ip u s' ≤ ip u s) := by
  obtain ⟨w, hpos, hsum, hxw, hord⟩ := hx
  have hstrict : ∀ s ∈ V, ∀ s' ∈ V, ip u s < ip u s' → w s < w s' := by
    intro s hs s' hs' hlt
    have h1 := hord s hs s' hs' hlt
    have h2 := hpos s' hs'
    nlinarith
  refine ⟨w, hpos, hsum, hxw, hstrict, fun s hs hmax s' hs' => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hstrict s hs s' hs' hlt
  have := hmax s' hs'
  linarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : ε < 1) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
      (∀ s ∈ V, ∀ s' ∈ V, ip u s < ip u s' → w s < w s') ∧
      (∀ s ∈ V, (∀ s' ∈ V, w s' ≤ w s) → ∀ s' ∈ V, ip u s' ≤ ip u s) :=
  ProperEqExtensive.Sec3.properBRVert_strict_order' V u ε hε x hx
