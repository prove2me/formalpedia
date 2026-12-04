-- Prove2me | Theorems.hex_30.hex_bd.Thm_GlobalTheory_CompanionTheory_CuspFinDeriv_splitCentre_eq_infGL
-- name    : GlobalTheory.CompanionTheory.CuspFinDeriv.splitCentre_eq_infGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:48.269498+00:00
-- url     : https://prove2.me/theorems/30bd2768-df8e-51be-94d9-57aa0c8a806e
-- title:
--   Cusp Fin Deriv: split Centre eq inf GL
-- statement:
--   The Cusp Fin Deriv construction uses the split Centre eq inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreDerivativeLieAction.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreDerivativeLieAction.lean#L16-L16

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFinDeriv
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)

theorem GlobalTheory.CompanionTheory.CuspFinDeriv.splitCentre_eq_infGL (t : ℝ) : GlobalTheory.UnitaryBC.splitCentre E a t = infGL E a (cExp E a t) := by sorry
