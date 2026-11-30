-- Prove2me | Theorems.hex_08.hex_f7.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_exists_hilbertBasis_common_eigenvectors
-- name    : GroundTheory.Automorphic.CompactSelfAdjoint.exists_hilbertBasis_common_eigenvectors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:30.211973+00:00
-- url     : https://prove2.me/theorems/08f72a86-e8df-49ef-9d2d-393c3161a11f
-- title:
--   Compact Self Adjoint: exists hilbert Basis common eigenvectors
-- statement:
--   The Compact Self Adjoint construction uses the exists hilbert Basis common eigenvectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactSelfAdjoint.lean#L339-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactSelfAdjoint.lean#L339-L364

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactSelfAdjoint
open Module End Submodule Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
variable [CompleteSpace E]

theorem GroundTheory.Automorphic.CompactSelfAdjoint.exists_hilbertBasis_common_eigenvectors {ι : Type*} (T : ι → E →L[𝕜] E)
    (hT : ∀ i, IsCompactOperator (T i)) (hT' : ∀ i, IsSelfAdjoint (T i))
    (hC : ∀ i j, Commute (T i) (T j)) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E), ⇑b = ((↑) : s → E) ∧
      ∀ v ∈ s, ∀ i, ∃ μ : ℝ, T i v = (μ : 𝕜) • v := by sorry
