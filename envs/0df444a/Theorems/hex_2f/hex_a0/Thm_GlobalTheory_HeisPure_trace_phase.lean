-- Prove2me | Theorems.hex_2f.hex_a0.Thm_GlobalTheory_HeisPure_trace_phase
-- name    : GlobalTheory.HeisPure.trace_phase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:21:57.89927+00:00
-- url     : https://prove2.me/theorems/2fa0f879-f20c-51c8-b854-cd5c39984da2
-- title:
--   Heis Pure: trace phase
-- statement:
--   The Heis Pure construction uses the trace phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L27-L41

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

theorem GlobalTheory.HeisPure.trace_phase {κ : Type} [Fintype κ] (x a b : κ → AF F) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (x ⬝ᵥ b + ⅟(2 : AF F) * (a ⬝ᵥ b))) =
      GlobalTheory.ArchUniq.trP F κ (GlobalTheory.ArchUniq.locV x) (GlobalTheory.ArchUniq.locV b) +
        GlobalTheory.ArchUniq.trP F κ (GlobalTheory.ArchUniq.locV a) (GlobalTheory.ArchUniq.locV b) / 2 := by sorry
