-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_two_pow_ne_top__aefafa26487f
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:23:43.150946+00:00
-- url     : https://prove2.me/submissions/d380362b-9f13-455c-8772-6ba84a72b92d

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
theorem _root_.solution (k : ℕ) : (2 ^ k : ℝ≥0∞) ≠ ∞ := by
  exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top

