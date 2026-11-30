-- Prove2me | Theorems.hex_06.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_monomial_case_ac49795e3921
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_monomial_case_ac49795e3921
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:02:05.846402+00:00
-- url     : https://prove2.me/theorems/0646bced-6f94-5d5e-bacd-109b55783a0e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique monomial case ac49795e3921: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique monomial case ac49795e3921
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique monomial case ac49795e3921 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique monomial case ac49795e3921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L259-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L259-L289

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_monomial_case_ac49795e3921 (hj : j ≤ N) (L : RootPoly Ψ N →ₗ[ℚ] ℚ)
    (hL : ∀ w, IsBlockPerm Ψ N j w → ∀ P, L (rename (weylAct Ψ N w) P) = weylSign Ψ N w * L P)
    (hdeg0 : ∀ b : Ψ × Fin N →₀ ℕ, b.degree ≠ (rhoBlock Ψ N j).degree → L (monomial b 1) = 0)
    (b : Ψ × Fin N →₀ ℕ) :
    L (monomial b 1) = L (monomial (rhoBlock Ψ N j) 1) * blockInt Ψ N j (monomial b 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«monomial_case» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_monomial_case_ac49795e3921
