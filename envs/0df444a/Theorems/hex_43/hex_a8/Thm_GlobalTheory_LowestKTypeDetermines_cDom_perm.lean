-- Prove2me | Theorems.hex_43.hex_a8.Thm_GlobalTheory_LowestKTypeDetermines_cDom_perm
-- name    : GlobalTheory.LowestKTypeDetermines.cDom_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:02.390722+00:00
-- url     : https://prove2.me/theorems/43a83cb5-b60d-5e8d-a753-e05f33caa2fe
-- title:
--   Lowest KType Determines: c Dom perm
-- statement:
--   The Lowest KType Determines construction uses the c Dom perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L116-L131

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem GlobalTheory.LowestKTypeDetermines.cDom_perm (s : Equiv.Perm (Fin n)) (hε : ∀ a, ε' a = ε (s a))
    (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) {μ Λ : Fin n → ℝ} (h : CDom ε μ Λ) :
    CDom ε' (μ ∘ s) (Λ ∘ s) := by sorry
