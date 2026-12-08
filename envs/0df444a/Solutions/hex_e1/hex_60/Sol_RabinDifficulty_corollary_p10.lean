-- Prove2me | solution 1 for RabinDifficulty.corollary_p10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:16:21.091728+00:00
-- url     : https://prove2.me/submissions/8f1ff6c5-afbe-4949-b858-ad616e6c9ff9

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder
open RabinDifficulty

open PostSystem

/-- Corollary (unnumbered, p. 10, PDF 13): if `g ≺ f` then `f ⊀ g` (every measure on proofs). -/
theorem solution (m : ProofMeasure) (g f : ℕ → ℕ) (hgf : Harder m g f) :
    ¬ Harder m f g := by
  intro hfg
  obtain ⟨_, M, ω', hM, h1⟩ := hgf
  obtain ⟨_, M₂, ω₂, hM₂, h2⟩ := hfg
  obtain ⟨n₀, hn₀⟩ := h1 M₂ ω₂ hM₂
  obtain ⟨n₁, hn₁⟩ := h2 M ω' hM
  have a := hn₀ (max n₀ n₁ + 1) (by omega)
  have b := hn₁ (max n₀ n₁ + 1) (by omega)
  exact lt_asymm a b


