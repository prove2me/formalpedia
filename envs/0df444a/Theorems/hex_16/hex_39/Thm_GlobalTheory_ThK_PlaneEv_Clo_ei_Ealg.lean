-- Prove2me | Theorems.hex_16.hex_39.Thm_GlobalTheory_ThK_PlaneEv_Clo_ei_Ealg
-- name    : GlobalTheory.ThK.PlaneEv.Clo.ei_Ealg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:12.519146+00:00
-- url     : https://prove2.me/theorems/1639864b-9c4b-55f9-a3f1-d45f3b1e4d39
-- title:
--   Clo: ei Ealg
-- statement:
--   The Clo construction uses the ei Ealg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L241-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L241-L261

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
variable (hD : HasDH F (Fin n × Fin d))

theorem GlobalTheory.ThK.PlaneEv.Clo.ei_Ealg (P₁ : Submodule ℂ (SInf F (Fin n × Fin d₁)))
    (hP : ∀ (a b : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F), ∀ g ∈ P₁, ∀ g₁ : SInf F (Fin n × Fin d₁),
      ⇑g₁ = dH a b ⇑g → g₁ ∈ P₁) :
    ∀ S ∈ Ealg hd hD, ∀ g, ei F hd g ∈ P₁ → ei F hd (S g) ∈ P₁ := by sorry
