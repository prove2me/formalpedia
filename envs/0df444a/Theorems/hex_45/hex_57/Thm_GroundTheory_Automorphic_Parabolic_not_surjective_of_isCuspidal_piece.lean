-- Prove2me | Theorems.hex_45.hex_57.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_isCuspidal_piece
-- name    : GroundTheory.Automorphic.Parabolic.not_surjective_of_isCuspidal_piece
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:36.061482+00:00
-- url     : https://prove2.me/theorems/45577733-1a1f-5699-9113-dd1337f52f9d
-- title:
--   Parabolic: not surjective of is Cuspidal piece
-- statement:
--   The Parabolic construction uses the not surjective of is Cuspidal piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L412-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L412-L429

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
universe u
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.not_surjective_of_isCuspidal_piece [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b)
    (hprop : ∃ a b, δ a = δ b ∧ β (w a) ≠ β (w b))
    {U : Type*} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ (levi F n δ) U}
    [τ.IsIrreducible] (hτ : IsSmooth τ) (hτc : IsCuspidal τ)
    (C : Subrepresentation (indRep (cellLeviSub F β δ w) (normInducing σ δ w)))
    (p : Representation.IntertwiningMap C.toRepresentation τ) : ¬ Function.Surjective p := by sorry
