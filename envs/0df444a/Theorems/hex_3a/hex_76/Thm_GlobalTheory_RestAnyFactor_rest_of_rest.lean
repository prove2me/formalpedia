-- Prove2me | Theorems.hex_3a.hex_76.Thm_GlobalTheory_RestAnyFactor_rest_of_rest
-- name    : GlobalTheory.RestAnyFactor.rest_of_rest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:22.829547+00:00
-- url     : https://prove2.me/theorems/3a761a86-c512-5540-87f1-b57919133e63
-- title:
--   Rest Any Factor: rest of rest
-- statement:
--   The Rest Any Factor construction uses the rest of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L96-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L96-L152

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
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
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RestAnyFactor.rest_of_rest : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (κ : Type) [Fintype κ] (φ ψ : (κ → Fv F v) → ℂ)
    (r : (κ → AF F) → ℂ), φ ∈ SB (κ → Fv F v) → φ ≠ 0 → Rest (evFin F v) φ r → ψ ∈ SB (κ → Fv F v) →
    Rest (evFin F v) ψ r := by sorry
