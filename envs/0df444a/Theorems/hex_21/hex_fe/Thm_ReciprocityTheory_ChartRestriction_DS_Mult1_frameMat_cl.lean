-- Prove2me | Theorems.hex_21.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_frameMat_cl
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.frameMat_cl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:02:11.739477+00:00
-- url     : https://prove2.me/theorems/21feacc6-df7f-41f7-882b-050c00e58461
-- title:
--   Mult1: frame Mat cl
-- statement:
--   The Mult1 construction uses the frame Mat cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JFrameA.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JFrameA.lean#L41-L42

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_97.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JFrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k : ℕ) (u : Fin (k + 1) → ℂ)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.frameMat_cl (x : Fin k) : frameMat k u x.castSucc (Fin.last k) = u x.castSucc := by sorry
