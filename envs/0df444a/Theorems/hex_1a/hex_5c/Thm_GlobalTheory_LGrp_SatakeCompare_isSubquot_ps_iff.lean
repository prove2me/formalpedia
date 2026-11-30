-- Prove2me | Theorems.hex_1a.hex_5c.Thm_GlobalTheory_LGrp_SatakeCompare_isSubquot_ps_iff
-- name    : GlobalTheory.LGrp.SatakeCompare.isSubquot_ps_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T17:57:29.4078+00:00
-- url     : https://prove2.me/theorems/1a5c4a72-191e-4d60-96d2-69342803ea61
-- title:
--   Satake Compare: is Subquot ps iff
-- statement:
--   The Satake Compare construction uses the is Subquot ps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSubquotSmIndCongr.lean#L156-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSubquotSmIndCongr.lean#L156-L171

import Mathlib
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_43.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriangularOneAddMat
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.LGrp ValuativeRel
open scoped NNReal
open GlobalTheory GlobalTheory.LGrp GlobalTheory.LGrp.SatakeCompare
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (n : Type) [Fintype n] [DecidableEq n] [LinearOrder n]
open MeasureTheory ValuativeRel
open scoped NNReal
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (n : Type) [Fintype n] [DecidableEq n] [LinearOrder n]

theorem GlobalTheory.LGrp.SatakeCompare.isSubquot_ps_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL n k) V) (α : n → ℂˣ) :
    _root_.GlobalTheory.LGrp.IsSubquot π (_root_.GlobalTheory.LGrp.psGL k α) ↔
      _root_.GlobalTheory.SmGL.IsSubquotient π
        (_root_.GlobalTheory.SmGL.prinSeries fun i => _root_.GlobalTheory.SmGL.unrChar k (α i)) := by sorry
