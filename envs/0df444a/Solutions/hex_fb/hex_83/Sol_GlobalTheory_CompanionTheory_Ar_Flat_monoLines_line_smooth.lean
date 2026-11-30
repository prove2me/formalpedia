-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.monoLines_line_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:14:42.49234+00:00
-- url     : https://prove2.me/submissions/b5acaa6c-ab6a-4f3e-91ae-da2356aa511a

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_cc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MonoLinesLineSmooth
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_line_smooth_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (M : RootModel Ψ N) (t : ℝ) (m : Option (Ψ × Fin N) →₀ ℕ) (d : ℕ) (k : Fin d) :
    IsSmoothHerm (monoLines (M.line t) m d k) := by
  unfold monoLines
  split_ifs with h
  · exact line_smooth_at M t _
  · exact contDiffOn_const
end GlobalTheory.CompanionTheory.Ar.Flat
