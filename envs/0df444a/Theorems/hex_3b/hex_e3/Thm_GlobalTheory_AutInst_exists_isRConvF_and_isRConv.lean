-- Prove2me | Theorems.hex_3b.hex_e3.Thm_GlobalTheory_AutInst_exists_isRConvF_and_isRConv
-- name    : GlobalTheory.AutInst_exists_isRConvF_and_isRConv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:09:21.088348+00:00
-- url     : https://prove2.me/theorems/3be3ffa7-838c-5def-9aac-22ee367f5c96
-- title:
--   Global Theory: Aut Inst exists is RConv F and is RConv
-- statement:
--   The Global Theory construction uses the Aut Inst exists is RConv F and is RConv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsWeakIntegralOfStronglyContinuous.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsWeakIntegralOfStronglyContinuous.lean#L45-L54

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepresentationUnitaryMulContinuousStatement
import Definitions.hex_47.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPointsStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.AutInst_exists_isRConvF_and_isRConv : ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA), I.IsFundDom (I.muA μf) fund → ∀ R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRightReg μf fund R → (∀ e : I.Gf → ℂ, Integrable e μf → ∃ T, I.IsRConvF μf fund R e T) ∧ ∀ φ : I.GA → ℂ, Integrable φ (I.muA μf) → ∃ T, I.IsRConv μf fund R φ T := by sorry
