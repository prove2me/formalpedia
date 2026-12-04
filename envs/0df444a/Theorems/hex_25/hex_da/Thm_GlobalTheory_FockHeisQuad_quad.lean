-- Prove2me | Theorems.hex_25.hex_da.Thm_GlobalTheory_FockHeisQuad_quad
-- name    : GlobalTheory.FockHeisQuad.quad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:25:16.157581+00:00
-- url     : https://prove2.me/theorems/25da40e3-ec7a-551a-9527-85f8093ff0ce
-- title:
--   Fock Heis Quad: quad
-- statement:
--   The Fock Heis Quad construction uses the quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L47-L58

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
noncomputable section
open GlobalTheory GlobalTheory.FockHeisQuad

theorem GlobalTheory.FockHeisQuad.quad {A : Type} [Ring A] [Algebra ℂ A] (U V X L : A) (c p ε : ℂ) (hc : c * c = 2 * p) (hp : p ≠ 0)
    (hε : ε = 1 ∨ ε = -1) :
    (4 * p * Complex.I)⁻¹ • ((ε / 4) • (((c • (U - V)) * (c • (Complex.I • (X + ε • L))) +
        (c • (Complex.I • (X + ε • L))) * (c • (U - V))) -
      ((c • (Complex.I • (U + V))) * (c • (X - ε • L)) + (c • (X - ε • L)) * (c • (Complex.I • (U + V)))))) =
      (1 / 4 : ℂ) • ((U * L + L * U) - ε • (V * X + X * V)) := by sorry
