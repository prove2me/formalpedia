-- Prove2me | Theorems.hex_21.hex_52.Thm_GlobalTheory_SWQ_Model_exists_fin
-- name    : GlobalTheory.SWQ.Model.exists_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:46:12.470593+00:00
-- url     : https://prove2.me/theorems/21526e79-2ec6-5da4-81e3-89f6f1206ef0
-- title:
--   Model: exists fin
-- statement:
--   The Model construction uses the exists fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NullOfFiniteCurve.lean#L99-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NullOfFiniteCurve.lean#L99-L134

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.Model
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.Model.exists_fin (ψ : AddChar (AF F) ℂ) [IsTotallyReal F] (hψ : IsCharAF F ψ) (a : Fin N → F)
    (ha : ∀ l, a l ≠ 0) (hN : 0 < N) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (μ : Measure (Fin N → Fv F v)) (ν : Measure (Fv F v)) (f : Fv F v → Measure (Fin N → Fv F v)),
      SelfDual μ (fun x y => psiV F ψ v (Bd (Fv F v) a x y)) ∧ SdR (Fv F v) (psiV F ψ v) ν ∧
      IsFibreFamily μ (qd (Fv F v) a) id Set.univ ν {c | c ≠ 0} f := by sorry
