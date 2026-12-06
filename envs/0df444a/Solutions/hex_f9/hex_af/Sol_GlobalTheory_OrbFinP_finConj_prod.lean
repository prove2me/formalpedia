-- Prove2me | solution 1 for GlobalTheory.OrbFinP.finConj_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:27:41.759592+00:00
-- url     : https://prove2.me/submissions/aaa7d8a4-2559-4f7b-8a75-3ae22ecf1e83

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP
namespace GlobalTheory.OrbFinP
theorem _root_.solution {H₁ H₂ : Type} [Group H₁] [Group H₂] (U₁ : Subgroup H₁) (U₂ : Subgroup H₂) (a₁ : H₁)
    (a₂ : H₂) (h₁ : FinConj U₁ a₁) (h₂ : FinConj U₂ a₂) : FinConj (U₁.prod U₂) (a₁, a₂) := by
  intro E
  obtain ⟨D₁, hD₁⟩ := h₁ (E.image Prod.fst)
  obtain ⟨D₂, hD₂⟩ := h₂ (E.image Prod.snd)
  refine ⟨D₁ ×ˢ D₂, fun x ⟨e, he, k, hk, hx⟩ => ?_⟩
  have hk' := Subgroup.mem_prod.1 hk
  obtain ⟨t₁, ht₁, d₁, hd₁, k₁, hk₁, hx₁⟩ :=
    hD₁ x.1 ⟨e.1, Finset.mem_image_of_mem _ he, k.1, hk'.1, congrArg Prod.fst hx⟩
  obtain ⟨t₂, ht₂, d₂, hd₂, k₂, hk₂, hx₂⟩ :=
    hD₂ x.2 ⟨e.2, Finset.mem_image_of_mem _ he, k.2, hk'.2, congrArg Prod.snd hx⟩
  exact ⟨(t₁, t₂), Prod.ext ht₁ ht₂, (d₁, d₂), Finset.mem_product.2 ⟨hd₁, hd₂⟩, (k₁, k₂),
    Subgroup.mem_prod.2 ⟨hk₁, hk₂⟩, Prod.ext hx₁ hx₂⟩
end GlobalTheory.OrbFinP
