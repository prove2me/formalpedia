-- Prove2me | Theorems.hex_22.hex_be.Thm_GlobalTheory_ConeSliceWeak_tendsto_apply
-- name    : GlobalTheory.ConeSliceWeak.tendsto_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:31.786947+00:00
-- url     : https://prove2.me/theorems/22be27ae-3150-53b2-bd41-51e38358bf55
-- title:
--   Cone Slice Weak: tendsto apply
-- statement:
--   The Cone Slice Weak construction uses the tendsto apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L20-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLevelMeasure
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceWeak
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall

theorem GlobalTheory.ConeSliceWeak.tendsto_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Type} [TopologicalSpace K] [WeaklyLocallyCompactSpace K] (M : K → SchwartzMap V ℂ →L[ℂ] ℂ)
    (hM : ∀ f, Continuous fun k => M k f) {ι : Type} {𝓕 : Filter ι} {κ : ι → K} {k₀ : K} (hκ : Tendsto κ 𝓕 (𝓝 k₀))
    {u : ι → SchwartzMap V ℂ} {f₀ : SchwartzMap V ℂ} (hu : Tendsto u 𝓕 (𝓝 f₀)) :
    Tendsto (fun i => M (κ i) (u i)) 𝓕 (𝓝 (M k₀ f₀)) := by sorry
