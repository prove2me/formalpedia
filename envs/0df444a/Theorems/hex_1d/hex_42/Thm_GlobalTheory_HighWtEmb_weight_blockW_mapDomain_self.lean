-- Prove2me | Theorems.hex_1d.hex_42.Thm_GlobalTheory_HighWtEmb_weight_blockW_mapDomain_self
-- name    : GlobalTheory.HighWtEmb.weight_blockW_mapDomain_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:22:01.185476+00:00
-- url     : https://prove2.me/theorems/1d426a62-3cf8-5ec3-92ad-b4a2caaec08d
-- title:
--   High Wt Emb: weight block W map Domain self
-- statement:
--   The High Wt Emb construction uses the weight block W map Domain self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorReductionWeightProjector.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorReductionWeightProjector.lean#L57-L60

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_65.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorReductionWeightProjector
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
open GlobalTheory GlobalTheory.HighWtEmb

theorem GlobalTheory.HighWtEmb.weight_blockW_mapDomain_self (N : ℕ) {ι : Type} [DecidableEq ι] (τ : ι) (d : Fin N × Fin N →₀ ℕ) :
    Finsupp.weight (blockW N τ) (Finsupp.mapDomain (fun v => ((τ, v) : BVar N ι)) d) = Finsupp.weight (rowW N N) d := by sorry
