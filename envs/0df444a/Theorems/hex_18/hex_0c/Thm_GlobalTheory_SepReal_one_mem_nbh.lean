-- Prove2me | Theorems.hex_18.hex_0c.Thm_GlobalTheory_SepReal_one_mem_nbh
-- name    : GlobalTheory.SepReal.one_mem_nbh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:09.830126+00:00
-- url     : https://prove2.me/theorems/180c72c0-0840-553b-ba57-26efe62dc1c7
-- title:
--   Sep Real: one mem nbh
-- statement:
--   The Sep Real construction uses the one mem nbh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L158-L159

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

theorem GlobalTheory.SepReal.one_mem_nbh {m : ℕ} (ε : Fin m → Bool) {δ : ℝ} (h : 0 ≤ δ) : (1 : UJ ε) ∈ nbh ε δ := by sorry
