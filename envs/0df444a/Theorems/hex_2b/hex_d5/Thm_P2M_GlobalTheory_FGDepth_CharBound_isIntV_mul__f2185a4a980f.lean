-- Prove2me | Theorems.hex_2b.hex_d5.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f
-- name    : P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:55:38.462158+00:00
-- url     : https://prove2.me/theorems/2bd5f1cc-0bc3-40d0-8ef8-17145a502cad
-- title:
--   P2 M Global Theory FGDepth Char Bound is Int V mul  f2185a4a980f: P2 M Global Theory FGDepth Char Bound is Int V mul  f2185a4a980f
-- statement:
--   The P2 M Global Theory FGDepth Char Bound is Int V mul  f2185a4a980f construction uses the P2 M Global Theory FGDepth Char Bound is Int V mul  f2185a4a980f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L19-L23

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

theorem P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f {v : AddValuation C (WithTop ℝ)} {x y : C} (hx : IsIntV v x) (hy : IsIntV v y) :
    IsIntV v (x * y) := by sorry

alias «GlobalTheory».«FGDepth».«CharBound».«isIntV_mul'» := P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f
