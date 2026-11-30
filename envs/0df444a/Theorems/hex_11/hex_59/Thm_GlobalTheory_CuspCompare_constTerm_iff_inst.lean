-- Prove2me | Theorems.hex_11.hex_59.Thm_GlobalTheory_CuspCompare_constTerm_iff_inst
-- name    : GlobalTheory.CuspCompare.constTerm_iff_inst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:38:30.181388+00:00
-- url     : https://prove2.me/theorems/11593a18-5d45-54fe-a3de-47ff201b0fcc
-- title:
--   Cusp Compare: const Term iff inst
-- statement:
--   The Cusp Compare construction uses the const Term iff inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L465-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L465-L498

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
open Formalism.MainNotions.S Formalism.UG NumberField
open scoped TensorProduct

theorem GlobalTheory.CuspCompare.constTerm_iff_inst (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
    {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G'] (T : G' ≃* I.GA)
    (hT : Continuous T ∧ Continuous T.symm) (Q N : Subgroup G') (hQ : ∀ h, h ∈ Q ↔ T h ∈ I.GFset)
    (W : Submodule I.E (Fin I.n → I.E)) (hW : I.IsIsot W) (hm : ∀ h, h ∈ N ↔ T h ∈ I.NA W)
    (f : I.GA → ℂ) (hf : Continuous f) (hi : ∀ γ ∈ I.GFset, ∀ y, f (γ * y) = f y) :
    (∀ (μ : Measure N) (𝓕 : Set N), μ.IsHaarMeasure → IsFundamentalDomain (Q.subgroupOf N) 𝓕 μ →
        ∀ g, ∫ n in 𝓕, f (T ((n : G') * g)) ∂μ = 0) ↔
      ∀ ν, I.IsNQuotMeas W ν → ∀ᵐ x ∂(I.muA μf), ∫ m, f (m * x) ∂ν = 0 := by sorry
