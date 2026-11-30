-- Prove2me | Theorems.hex_12.hex_af.Thm_GlobalTheory_SepReal_exp_entry
-- name    : GlobalTheory.SepReal.exp_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:41.224456+00:00
-- url     : https://prove2.me/theorems/12affaf8-8df1-4afb-81b8-9e1ab5b0fd04
-- title:
--   Sep Real: exp entry
-- statement:
--   The Sep Real construction uses the exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L166-L170

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
attribute [instance] TensDat.nK TensDat.iK
open scoped ContDiff
open GlobalTheory.Survey.MatrixExponentialEntries (chi)

theorem GlobalTheory.SepReal.exp_entry (X : Mat 1) : (NormedSpace.exp X) 0 0 = Complex.exp (X 0 0) := by sorry
