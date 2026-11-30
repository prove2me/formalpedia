-- Prove2me | Theorems.hex_1b.hex_20.Thm_CompanionTheory_D_gk_HC_form_propD
-- name    : CompanionTheory.D.gk.HC.form_propD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:29:44.461425+00:00
-- url     : https://prove2.me/theorems/1b20e90c-79c3-5b5f-ab33-2316a2de6f38
-- title:
--   HC: form prop D
-- statement:
--   The HC construction uses the form prop D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L204-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L204-L347

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
variable {p q : ℕ} {M : GKMod p q} {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem CompanionTheory.D.gk.HC.form_propD (ι₁ : M.V →ₗ[ℂ] H₁) (ι₂ : M.V →ₗ[ℂ] H₂) (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (s₁ : SkewD M ι₁) (s₂ : SkewD M ι₂) (hI : Formalism.MainNotions.SchurIrreducible.IrrGK M)
    (hA : Formalism.MainNotions.SchurIrreducible.AdmGK M) : ∃ c : ℝ, 0 < c ∧ ∀ v w, ⟪ι₂ v, ι₂ w⟫_ℂ = (c : ℂ) * ⟪ι₁ v, ι₁ w⟫_ℂ := by sorry
