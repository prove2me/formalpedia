-- Prove2me | Theorems.hex_05.hex_2e.Thm_GlobalTheory_RealWeil_SchurSchwartz_pPart_modPt
-- name    : GlobalTheory.RealWeil.SchurSchwartz.pPart_modPt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:31:21.454704+00:00
-- url     : https://prove2.me/theorems/052e6601-424e-509a-b5e2-9760a8ff064e
-- title:
--   Schur Schwartz: p Part mod Pt
-- statement:
--   The Schur Schwartz construction uses the p Part mod Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzUnitaryIntertwinerScalar.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzUnitaryIntertwinerScalar.lean#L19-L20

import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open MeasureTheory Complex
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.SchurSchwartz
variable {l : Type} [Fintype l]

theorem GlobalTheory.RealWeil.SchurSchwartz.pPart_modPt (q : EuclideanSpace ℝ l) : pPart (modPt q) = 0 := by sorry
