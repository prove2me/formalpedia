-- Prove2me | solution 1 for gleason_theorem_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:41:44.501808+00:00
-- url     : https://prove2.me/submissions/fb20cba7-c590-4a86-a881-e638b9876d00

module
public import Definitions.hex_e4.hex_27.Def_GleasonFinite
public import Definitions.hex_44.hex_f6.Def_GleasonFinite_Solution
public import Theorems.hex_14.hex_0c.Thm_GleasonFinite_gleason_of_matrix


set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) := by
  exact GleasonFinite.gleason_of_matrix hdim f
