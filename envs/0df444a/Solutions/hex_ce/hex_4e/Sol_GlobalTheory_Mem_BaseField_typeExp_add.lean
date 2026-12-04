-- Prove2me | solution 1 for GlobalTheory.Mem.BaseField.typeExp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:56:05.264488+00:00
-- url     : https://prove2.me/submissions/0d7f0196-435b-4710-bc93-c0ce7eb9848a

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FoundationsPrimeFact
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_Mem_BaseField_emb_cm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseField
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.BaseField
theorem _root_.solution (p q : ℕ) (σ : H.E →+* ℂ) :
    typeExp H p q σ + typeExp H p q (ComplexEmbedding.conjugate σ) = p + q := by
  unfold typeExp
  by_cases h : ∃ t : Tau R, H.emb t = σ
  · rw [if_pos h, if_neg ((emb_cm H σ).1 h)]
  · rw [if_neg h, if_pos (not_not.1 (fun h' => h ((emb_cm H σ).2 h'))), add_comm]
end GlobalTheory.Mem.BaseField
