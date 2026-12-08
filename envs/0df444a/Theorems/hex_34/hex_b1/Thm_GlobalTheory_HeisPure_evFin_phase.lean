-- Prove2me | Theorems.hex_34.hex_b1.Thm_GlobalTheory_HeisPure_evFin_phase
-- name    : GlobalTheory.HeisPure.evFin_phase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:21:38.957045+00:00
-- url     : https://prove2.me/theorems/34b1216e-96b1-5c95-8c96-7158958751ae
-- title:
--   Heis Pure: ev Fin phase
-- statement:
--   The Heis Pure construction uses the ev Fin phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L21-L25

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_5f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProduct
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
noncomputable section
open GlobalTheory GlobalTheory.HeisPure
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisPure.evFin_phase {κ : Type} [Fintype κ] (v : Pl F) {_ : Invertible (2 : Fv F v)} (x a b : κ → AF F) :
    evFin F v (x ⬝ᵥ b + ⅟(2 : AF F) * (a ⬝ᵥ b)) =
      (fun i => evFin F v (x i)) ⬝ᵥ (fun i => evFin F v (b i)) +
        ⅟(2 : Fv F v) * ((fun i => evFin F v (a i)) ⬝ᵥ (fun i => evFin F v (b i))) := by sorry
