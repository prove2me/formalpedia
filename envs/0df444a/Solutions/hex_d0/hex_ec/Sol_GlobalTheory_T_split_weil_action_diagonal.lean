-- Prove2me | solution 1 for GlobalTheory.T.split_weil_action_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:34.045488+00:00
-- url     : https://prove2.me/submissions/5fd5a0fe-0a74-44e3-8fab-da2283d5f34b

import Mathlib
import Definitions.hex_f5.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonal
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
import Theorems.hex_90.hex_09.Thm_GlobalTheory_CompanionTheory_SplitDiag_piS_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GL2LocalData.ForES fun F _ _ _ _ _ _ _ χ => ∀ (c₁ : Fˣ →* ℂˣ) (Φ : F × F → ℂ), IsLocallyConstant Φ → HasCompactSupport Φ →
  ∀ (a : Fˣ) (g : GL (Fin 2) F) (x : F × F),
    GL2LocalData.piS χ c₁ (dg2 a 1 * g) Φ x = ((c₁ a : ℂˣ) : ℂ) * mp a (1 / 2) * GL2LocalData.piS χ c₁ g Φ ((a : F) * x.1, x.2) := by
  first | exact @GlobalTheory.CompanionTheory.SplitDiag.piS_diag | exact GlobalTheory.CompanionTheory.SplitDiag.piS_diag | (intros; apply GlobalTheory.CompanionTheory.SplitDiag.piS_diag <;> assumption)
end _root_.GlobalTheory.T
