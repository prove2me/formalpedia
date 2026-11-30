-- Prove2me | solution 1 for RootFieldNumerics.Lin.shL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:52.033064+00:00
-- url     : https://prove2.me/submissions/b01caa22-1d77-4e8e-93d3-2ed087977761

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegLApply
import Theorems.hex_e4.hex_57.Thm_RootFieldNumerics_Lin_degL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.Lin
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics.Lin
theorem _root_.solution (j : ℕ) (τ : Ψ) (F : RP Ψ N) : shL j τ F = Sh j τ F := by
  rw [shL, LinearMap.comp_apply, degL_apply, Sh]
  congr 1
  simp
end RootFieldNumerics.Lin
