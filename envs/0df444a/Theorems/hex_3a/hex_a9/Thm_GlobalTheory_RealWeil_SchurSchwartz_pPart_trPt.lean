-- Prove2me | Theorems.hex_3a.hex_a9.Thm_GlobalTheory_RealWeil_SchurSchwartz_pPart_trPt
-- name    : GlobalTheory.RealWeil.SchurSchwartz.pPart_trPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:31:46.494044+00:00
-- url     : https://prove2.me/theorems/3aa93f1a-f167-5c76-8247-606f174ec115
-- title:
--   Schur Schwartz: p Part tr Pt
-- statement:
--   The Schur Schwartz construction uses the p Part tr Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzUnitaryIntertwinerScalar.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzUnitaryIntertwinerScalar.lean#L25-L26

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

theorem GlobalTheory.RealWeil.SchurSchwartz.pPart_trPt (p : EuclideanSpace ℝ l) : pPart (trPt p) = p := by sorry
