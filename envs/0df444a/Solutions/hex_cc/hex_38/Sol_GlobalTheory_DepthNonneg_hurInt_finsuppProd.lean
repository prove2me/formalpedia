-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_finsuppProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:58:46.678645+00:00
-- url     : https://prove2.me/submissions/afee986a-1c52-44ad-b3bd-290830292f70

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_28.hex_38.Thm_GlobalTheory_DepthNonneg_hurInt_pow
import Theorems.hex_1c.hex_cf.Thm_P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ τ : Type} [Fintype τ] (a : σ → MvPowerSeries τ C)
    (ha : ∀ s, HurInt v (a s)) (d : σ →₀ ℕ) : HurInt v (d.prod fun s e => a s ^ e) :=
  hurInt_finsuppProd' _ (fun s e => hurInt_pow (ha s) e) d
end GlobalTheory.DepthNonneg
