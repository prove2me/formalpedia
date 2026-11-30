-- Prove2me | solution 1 for P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_X__f794c25d80c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:00:33.366454+00:00
-- url     : https://prove2.me/submissions/5cad45bf-24d9-468c-ac76-772f888080c6

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_3b.hex_df.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_zero__6d87778b8961
import Theorems.hex_6b.hex_35.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_one__ecfb061fa073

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
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {σ : Type} (s : σ) :
    MvIsInt v (X s : MvPowerSeries σ C) := by
  classical
  intro α
  rw [coeff_X]
  split_ifs
  exacts [isIntV_one', isIntV_zero']
end GlobalTheory.FGDepth.CharBound
