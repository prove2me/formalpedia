-- Prove2me | Theorems.hex_28.hex_24.Thm_GlobalTheory_CasimirBound_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.CasimirBound.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:25.658897+00:00
-- url     : https://prove2.me/theorems/28240140-4a15-5d6c-b011-6480c77dafb2
-- title:
--   Casimir Bound: finite Ring sq sub mul sq eq of card
-- statement:
--   The Casimir Bound construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L36-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L36-L127

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
noncomputable section
open GlobalTheory GlobalTheory.CasimirBound
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}

theorem GlobalTheory.CasimirBound.finiteRing_sq_sub_mul_sq_eq_of_card [FiniteDimensional ℂ W] (hL : IsKLieAct actW)
    (hd : ∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) (hB : IsUnitary actW B) (c₀ : ℚ) (n : ℕ) :
    ∀ U : Submodule ℂ W, Module.finrank ℂ U ≤ n → KStable actW U →
    (∀ (ν : Ix R S → ℚ) y, y ∈ U → IsHW actW ν y → c₀ < casVal ν) →
    ∀ x ∈ U, x ≠ 0 → (c₀ : ℝ) * (B x x).re < (B x (casK actW x)).re := by sorry
