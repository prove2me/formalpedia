-- Prove2me | Theorems.hex_00.hex_61.Thm_GlobalTheory_FockHeisQuad_heisOp_single
-- name    : GlobalTheory.FockHeisQuad.heisOp_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:48.722297+00:00
-- url     : https://prove2.me/theorems/0061ca96-54a8-50d6-9155-eb20d7aa55f4
-- title:
--   Fock Heis Quad: heis Op single
-- statement:
--   The Fock Heis Quad construction uses the heis Op single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L14-L23

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.FockHeisQuad
variable {P Q R S : ℕ}

theorem GlobalTheory.FockHeisQuad.heisOp_single (a : Ix P Q) (b : Ix R S) (z : ℂ) :
    heisOp (Matrix.single a b z) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      (z • raiB (a, b) - (lineSign a b * star z) • lowB (a, b)) := by sorry
