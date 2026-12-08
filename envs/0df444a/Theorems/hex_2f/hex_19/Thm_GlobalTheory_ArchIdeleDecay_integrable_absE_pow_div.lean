-- Prove2me | Theorems.hex_2f.hex_19.Thm_GlobalTheory_ArchIdeleDecay_integrable_absE_pow_div
-- name    : GlobalTheory.ArchIdeleDecay.integrable_absE_pow_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:26:57.035039+00:00
-- url     : https://prove2.me/theorems/2f19ad71-a098-5de5-a868-141351211f3a
-- title:
--   Arch Idele Decay: integrable abs E pow div
-- statement:
--   The Arch Idele Decay construction uses the integrable abs E pow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecay.lean#L300-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecay.lean#L300-L327

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchIdeleDecay
open MeasureTheory Measure Set
open scoped ENNReal
attribute [local instance] secondCountable_unitsC borel_unitsC
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.ArchIdeleDecay.integrable_absE_pow_div : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ →
    ∀ (μ : Measure (idelesAt E (evI F))), μ.IsHaarMeasure → ∀ z : ℕ, 1 ≤ z →
    ∃ N : ℕ, Integrable (fun l : idelesAt E (evI F) => (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z /
      (1 + ∑ w, ‖piInf (B.emb w) (l.1 : AE F E)‖) ^ N) μ := by sorry
