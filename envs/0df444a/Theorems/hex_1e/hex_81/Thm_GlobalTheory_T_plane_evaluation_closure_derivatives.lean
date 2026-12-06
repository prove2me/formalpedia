-- Prove2me | Theorems.hex_1e.hex_81.Thm_GlobalTheory_T_plane_evaluation_closure_derivatives
-- name    : GlobalTheory.T.plane_evaluation_closure_derivatives
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:42:12.443694+00:00
-- url     : https://prove2.me/theorems/1e8132ee-1600-5054-8884-075fc9252604
-- title:
--   T: plane evaluation closure derivatives
-- statement:
--   The T construction uses the plane evaluation closure derivatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivativesStatement.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivativesStatement.lean#L9-L17

import Mathlib
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_b5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivativesStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.plane_evaluation_closure_derivatives : ∀ (F : Type) [Field F] [NumberField F] (n d d₁ : ℕ) (hd : d = d₁ + 2) (P₁ : Submodule ℂ (SInf F (Fin n × Fin d₁)))
    (G : Set (SInf F (Fin n × Fin d))), HasDH F (Fin n × Fin d) →
    (∀ (a b : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F), ∀ g ∈ P₁, ∀ g₁ : SInf F (Fin n × Fin d₁), ⇑g₁ = dH a b ⇑g → g₁ ∈ P₁) →
    (∀ f₀ ∈ G, ei F hd f₀ ∈ P₁ ∧ ∀ γ : Fin n × Fin d → mixedEmbedding.mixedSpace F, IsPl hd γ →
      ∃ β : Fin n × Fin d → mixedEmbedding.mixedSpace F, IsPl hd β ∧ ∃ c : ℂ, ∀ x, dH γ 0 ⇑f₀ x = c * dH 0 β ⇑f₀ x) →
    ∃ Q : Submodule ℂ (SInf F (Fin n × Fin d)), G ⊆ Q ∧
      (∀ (a b : Fin n × Fin d → mixedEmbedding.mixedSpace F), ∀ f ∈ Q, ∀ f₁ : SInf F (Fin n × Fin d), ⇑f₁ = dH a b ⇑f → f₁ ∈ Q) ∧
      ∀ f ∈ Q, ei F hd f ∈ P₁ := by sorry
