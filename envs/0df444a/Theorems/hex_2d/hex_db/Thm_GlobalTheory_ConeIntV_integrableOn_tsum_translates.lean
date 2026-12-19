-- Prove2me | Theorems.hex_2d.hex_db.Thm_GlobalTheory_ConeIntV_integrableOn_tsum_translates
-- name    : GlobalTheory.ConeIntV.integrableOn_tsum_translates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:11:10.566731+00:00
-- url     : https://prove2.me/theorems/2ddb833f-cde6-5dce-ab54-5832f8c187cb
-- title:
--   Cone Int V: integrable On tsum translates
-- statement:
--   The Cone Int V construction uses the integrable On tsum translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleIntegral.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleIntegral.lean#L20-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatibleStatement
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentityStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationArchimedeanIdentityStatement
import Definitions.hex_55.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegral
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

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
noncomputable section
open GlobalTheory GlobalTheory.ConeIntV

theorem GlobalTheory.ConeIntV.integrableOn_tsum_translates {G ι : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] [Countable ι]
    (μ : Measure G) [μ.IsMulLeftInvariant] (s : Set G) (u : G → ℂ) (r : ι → G)
    (hu : AEStronglyMeasurable u μ)
    (hs : ∀ i, NullMeasurableSet ((fun g => (r i)⁻¹ * g) ⁻¹' s) μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) fun i => (fun g => (r i)⁻¹ * g) ⁻¹' s))
    (hfin : ∫⁻ g in ⋃ i, (fun g => (r i)⁻¹ * g) ⁻¹' s, ‖u g‖ₑ ∂μ < ⊤) :
    IntegrableOn (fun g => ∑' i, u (r i * g)) s μ := by sorry
