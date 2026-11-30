-- Prove2me | solution 1 for P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_mul__928d570806b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:07:02.605022+00:00
-- url     : https://prove2.me/submissions/81395f66-a80b-4658-88bc-eaa06d7999b4

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_e2.hex_13.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25
import Theorems.hex_2b.hex_d5.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f
import Theorems.hex_3b.hex_df.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_zero__6d87778b8961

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
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {σ : Type} {F G : MvPowerSeries σ C}
    (hF : MvIsInt v F) (hG : MvIsInt v G) : MvIsInt v (F * G) := by
  classical
  intro α
  rw [coeff_mul]
  exact Finset.sum_induction _ (IsIntV v) (fun _ _ => isIntV_add') isIntV_zero'
    fun p _ => isIntV_mul' (hF _) (hG _)
end GlobalTheory.FGDepth.CharBound
