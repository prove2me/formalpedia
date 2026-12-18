-- Prove2me | Theorems.hex_11.hex_87.Thm_GlobalTheory_LevSrcCpl_levSrc_cpl
-- name    : GlobalTheory.LevSrcCpl.levSrc_cpl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:36:10.413393+00:00
-- url     : https://prove2.me/theorems/11870920-e7de-55bf-9aa6-4d01d44f3cd4
-- title:
--   Lev Src Cpl: lev Src cpl
-- statement:
--   The Lev Src Cpl construction uses the lev Src cpl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepAdelicDatumSourceLevelLaw.lean#L50-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepAdelicDatumSourceLevelLaw.lean#L50-L90

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepLevelLocalElementsValuesStatement
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsChartPointFramesMovedByLevelStatement
import Definitions.hex_47.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBasePointAdelicRightMulLevelStatement
import Definitions.hex_56.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepCharacterAtLevelDetMulTameValuesStatement
import Definitions.hex_43.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepAdelicDatumSourceLevelLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory GlobalTheory.LevSrcCpl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.LevSrcCpl.levSrc_cpl : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → MuLaw t u μ dtU → ∀ i hi, i = t.m2 → PtAway A a i hi →
  ∀ β β' (x x₁ : UA D i (Nat.le_of_succ_le hi)) (x' : UA D (i + 1) hi) (κ : ((St i (Nat.le_of_succ_le hi)).K β).lev.U) p p' p₁,
    x₁.1 = x.1 * κ.1 → IsPtAd A a i (Nat.le_of_succ_le hi) β x p → IsPtAd A a (i + 1) hi β' x' p' →
    IsPtAd A a i (Nat.le_of_succ_le hi) β x₁ p₁ → ∀ w,
    ((((St i (Nat.le_of_succ_le hi)).K β).lev.chi κ : ℂˣ) : ℂ) * t.seam.σ₀ (xiPt A i hi β β' p₁ p' w) =
      muOf t u μ dtU (i + 1) (Matrix.GeneralLinearGroup.det κ.1) * t.seam.σ₀ (xiPt A i hi β β' p p' w)) := by sorry
