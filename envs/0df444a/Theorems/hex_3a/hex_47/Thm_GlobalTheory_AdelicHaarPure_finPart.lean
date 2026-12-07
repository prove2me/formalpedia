-- Prove2me | Theorems.hex_3a.hex_47.Thm_GlobalTheory_AdelicHaarPure_finPart
-- name    : GlobalTheory.AdelicHaarPure.finPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:57:08.986458+00:00
-- url     : https://prove2.me/theorems/3a474640-d418-5439-9d4f-13ed3aa50da8
-- title:
--   Adelic Haar Pure: fin Part
-- statement:
--   The Adelic Haar Pure construction uses the fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdelicPureTensorEqProductLocal.lean#L32-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdelicPureTensorEqProductLocal.lean#L32-L121

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProd
import Definitions.hex_ae.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFiniteAdelicFactorOffPlaceStatement
import Definitions.hex_9c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicHaarSplitArchimedeanFiniteStatement
import Definitions.hex_46.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicHaarIntegralPointsOneStatement
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.AdelicHaarPure

theorem GlobalTheory.AdelicHaarPure.finPart (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] [MeasurableSpace (κ → Af F)] [BorelSpace (κ → Af F)]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (κ → Fv F v)] [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (κ → Fv F v)]
    (μf : Measure (κ → Af F)) [μf.IsAddHaarMeasure]
    (hμf : μf {y | ∀ i (v : HeightOneSpectrum (𝓞 F)), evalV F v (y i) ∈ v.adicCompletionIntegers F} = 1)
    (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (κ → Fv F v)) [∀ v, (μv v).IsAddHaarMeasure]
    (hμv : ∀ v, μv v {x | ∀ i, x i ∈ v.adicCompletionIntegers F} = 1)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (f : ∀ v : HeightOneSpectrum (𝓞 F), (κ → Fv F v) → ℝ≥0∞)
    (hf : ∀ v, Measurable (f v)) :
    ∫⁻ y, {y : κ → Af F | ∀ v ∉ S, ∀ i, evalV F v (y i) ∈ v.adicCompletionIntegers F}.indicator 1 y *
        ∏ v ∈ S, f v (fun i => evalV F v (y i)) ∂μf = ∏ v ∈ S, ∫⁻ t, f v t ∂(μv v) := by sorry
