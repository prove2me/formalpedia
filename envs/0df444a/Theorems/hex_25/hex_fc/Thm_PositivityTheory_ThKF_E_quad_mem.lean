-- Prove2me | Theorems.hex_25.hex_fc.Thm_PositivityTheory_ThKF_E_quad_mem
-- name    : PositivityTheory.ThKF.E.quad_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:52:59.918177+00:00
-- url     : https://prove2.me/theorems/25fc0b2d-6fbf-43d5-9707-4c55acdf8e9a
-- title:
--   E: quad mem
-- statement:
--   The E construction uses the quad mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/EqOfInner.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/EqOfInner.lean#L204-L206

import Mathlib
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_25.hex_b2.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_EqOfInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil
open scoped Real RealInnerProductSpace FourierTransform
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.E
variable {l : Type} [Fintype l] [DecidableEq l]

theorem PositivityTheory.ThKF.E.quad_mem (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) : quad X ∈ weylAlg l := by sorry
