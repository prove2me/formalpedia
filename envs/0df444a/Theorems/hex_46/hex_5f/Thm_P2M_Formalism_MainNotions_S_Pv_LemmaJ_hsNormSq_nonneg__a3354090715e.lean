-- Prove2me | Theorems.hex_46.hex_5f.Thm_P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e
-- name    : P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:47.050749+00:00
-- url     : https://prove2.me/theorems/465fd780-4356-51f7-8d22-dc71ba7ca78c
-- title:
--   P2 M Formalism Main Notions S Pv Lemma J hs Norm Sq nonneg  a3354090715e: P2 M Formalism Main Notions S Pv Lemma J hs Norm Sq nonneg  a3354090715e
-- statement:
--   The P2 M Formalism Main Notions S Pv Lemma J hs Norm Sq nonneg  a3354090715e construction uses the P2 M Formalism Main Notions S Pv Lemma J hs Norm Sq nonneg  a3354090715e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpBig.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpBig.lean#L17-L22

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

theorem P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A : Wq →L[ℂ] Wp) : 0 ≤ hsNormSq A := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«LemmaJ».«hsNormSq_nonneg'» := P2M_Formalism_MainNotions_S_Pv_LemmaJ_hsNormSq_nonneg__a3354090715e
