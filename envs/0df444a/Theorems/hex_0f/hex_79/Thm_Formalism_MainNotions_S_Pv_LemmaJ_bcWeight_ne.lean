-- Prove2me | Theorems.hex_0f.hex_79.Thm_Formalism_MainNotions_S_Pv_LemmaJ_bcWeight_ne
-- name    : Formalism.MainNotions.S.Pv.LemmaJ.bcWeight_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:26:51.014869+00:00
-- url     : https://prove2.me/theorems/0f791c8a-5fcd-5129-8bbb-287d97d5800c
-- title:
--   Lemma J: bc Weight ne
-- statement:
--   The Lemma J construction uses the bc Weight ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpBig.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpBig.lean#L60-L80

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_27.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SLemOm
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Pv.LemmaJ.bcWeight_ne {k r : ℕ} (hk : 2 ≤ k) {T T' : ℝ} {p : (Fin r → ℂ) × ℂ} (h : bcWeight k r T T' p ≠ 0) :
    (∀ a, p.1 a ≠ 0) ∧ T * T' < Complex.normSq p.2 := by sorry
