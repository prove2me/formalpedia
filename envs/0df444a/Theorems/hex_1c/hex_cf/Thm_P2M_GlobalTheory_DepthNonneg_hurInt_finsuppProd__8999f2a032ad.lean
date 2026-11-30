-- Prove2me | Theorems.hex_1c.hex_cf.Thm_P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad
-- name    : P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:38:43.472174+00:00
-- url     : https://prove2.me/theorems/1ccf0611-d1f3-42d1-9c42-5d90d51fe604
-- title:
--   P2 M Global Theory Depth Nonneg hur Int finsupp Prod  8999f2a032ad: P2 M Global Theory Depth Nonneg hur Int finsupp Prod  8999f2a032ad
-- statement:
--   The P2 M Global Theory Depth Nonneg hur Int finsupp Prod  8999f2a032ad construction uses the P2 M Global Theory Depth Nonneg hur Int finsupp Prod  8999f2a032ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L114-L117

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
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

theorem P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad {σ τ : Type} [Fintype τ] (g : σ → ℕ → MvPowerSeries τ C)
    (hg : ∀ s e, HurInt v (g s e)) (d : σ →₀ ℕ) : HurInt v (d.prod g) := by sorry

alias «GlobalTheory».«DepthNonneg».«hurInt_finsuppProd'» := P2M_GlobalTheory_DepthNonneg_hurInt_finsuppProd__8999f2a032ad
