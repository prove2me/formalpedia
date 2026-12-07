-- Prove2me | Theorems.hex_17.hex_04.Thm_GlobalTheory_ThK_PlaneCo_vacGlue_indicator
-- name    : GlobalTheory.ThK.PlaneCo.vacGlue_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:11:54.296613+00:00
-- url     : https://prove2.me/theorems/170471b7-8f05-5521-ba29-ec29fc8b1bc8
-- title:
--   Plane Co: vac Glue indicator
-- statement:
--   The Plane Co construction uses the vac Glue indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacGlueIndicator.lean#L187-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacGlueIndicator.lean#L187-L211

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {R : Type} [CommRing R] {κ κ' κ₁ : Type}

theorem GlobalTheory.ThK.PlaneCo.vacGlue_indicator {R : Type} [CommRing R] {κ κ' κ₁ : Type} (eq : κ ≃ κ' ⊕ κ₁) (S : Set R) :
    vacGlue eq (Set.indicator {y : κ' → R | ∀ k, y k ∈ S} 1) (Set.indicator {y : κ₁ → R | ∀ k, y k ∈ S} 1) =
      Set.indicator {y : κ → R | ∀ k, y k ∈ S} 1 := by sorry
