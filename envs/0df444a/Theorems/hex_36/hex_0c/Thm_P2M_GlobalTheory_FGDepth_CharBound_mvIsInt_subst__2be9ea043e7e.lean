-- Prove2me | Theorems.hex_36.hex_0c.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e
-- name    : P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:58.306905+00:00
-- url     : https://prove2.me/theorems/360ca102-aacb-5b24-982c-84e402617ddb
-- title:
--   P2 M Global Theory FGDepth Char Bound mv Is Int subst  2be9ea043e7e: P2 M Global Theory FGDepth Char Bound mv Is Int subst  2be9ea043e7e
-- statement:
--   The P2 M Global Theory FGDepth Char Bound mv Is Int subst  2be9ea043e7e construction uses the P2 M Global Theory FGDepth Char Bound mv Is Int subst  2be9ea043e7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L60-L69

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]

theorem P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e {v : AddValuation C (WithTop ℝ)} {σ τ : Type} {a : σ → MvPowerSeries τ C}
    (ha : HasSubst a) (hai : ∀ s, MvIsInt v (a s)) {F : MvPowerSeries σ C} (hF : MvIsInt v F) :
    MvIsInt v (subst a F) := by sorry

alias «GlobalTheory».«FGDepth».«CharBound».«mvIsInt_subst'» := P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e
