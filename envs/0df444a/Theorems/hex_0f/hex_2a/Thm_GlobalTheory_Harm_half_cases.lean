-- Prove2me | Theorems.hex_0f.hex_2a.Thm_GlobalTheory_Harm_half_cases
-- name    : GlobalTheory.Harm.half_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:56:09.554646+00:00
-- url     : https://prove2.me/theorems/0f2a7d3e-e322-4d9b-85bd-3bf35ffffe12
-- title:
--   Harm: half cases
-- statement:
--   The Harm construction uses the half cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L44-L47

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
include hσ hΨ

theorem GlobalTheory.Harm.half_cases (τ : ι) : Ψ τ ∨ ∃ τ', Ψ τ' ∧ τ = σ τ' := by sorry
