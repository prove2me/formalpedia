-- Prove2me | Theorems.hex_42.hex_f7.Thm_GlobalTheory_SgInf_EllName_rankOneInnerOperator_smul_smul_eq_mul_conj_smul
-- name    : GlobalTheory.SgInf.EllName.rankOneInnerOperator_smul_smul_eq_mul_conj_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:20:44.503125+00:00
-- url     : https://prove2.me/theorems/42f757c5-5f2a-4728-8265-e8c406563dad
-- title:
--   Ell Name: rank One Inner Operator smul smul eq mul conj smul
-- statement:
--   The Ell Name construction uses the rank One Inner Operator smul smul eq mul conj smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IintEqEll.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IintEqEll.lean#L11-L17

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmulStatement
import Definitions.hex_4c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IintEqEll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.EllName

theorem GlobalTheory.SgInf.EllName.rankOneInnerOperator_smul_smul_eq_mul_conj_smul {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (α β : ℂ) (a : Wp) (b : Wq) :
    rk1 (α • a) (β • b) = (α * (starRingEnd ℂ) β) • rk1 a b := by sorry
