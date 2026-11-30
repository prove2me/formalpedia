-- Prove2me | Theorems.hex_3a.hex_f5.Thm_UpperTheory_TP_RP_exists_act2_equivariant_nablaSq_map_hitting_joint
-- name    : UpperTheory.TP.RP.exists_act2_equivariant_nablaSq_map_hitting_joint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:03.430519+00:00
-- url     : https://prove2.me/theorems/3af5fd55-a0f6-54d3-8258-03150ee28b73
-- title:
--   RP: exists act2 equivariant nabla Sq map hitting joint
-- statement:
--   The RP construction uses the exists act2 equivariant nabla Sq map hitting joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct2EquivariantNablaSqMapHittingJoint.lean#L117-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct2EquivariantNablaSqMapHittingJoint.lean#L117-L178

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_c3.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct2EquivariantNablaSqMapHittingJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions UpperTheory.TP.RP MvPolynomial

theorem UpperTheory.TP.RP.exists_act2_equivariant_nablaSq_map_hitting_joint :
    ∀ {n d : ℕ} (h : n ≤ d) (lam' : DomWeight d) (c : ℤ) (μ : Fin n → ℕ),
      (∀ k : Fin d, lam'.w k = (if hk : (k : ℕ) < n then (μ ⟨k, hk⟩ : ℤ) else 0) + c) →
      ∃ i : nablaSq ℂ d lam' →ₗ[ℂ] PP n d, (∀ g x, i (GlobalTheory.Branching.sqRep ℂ d lam' g x) = act2 c g (i x)) ∧ ∃ x₀, i x₀ = joint h μ := by sorry
