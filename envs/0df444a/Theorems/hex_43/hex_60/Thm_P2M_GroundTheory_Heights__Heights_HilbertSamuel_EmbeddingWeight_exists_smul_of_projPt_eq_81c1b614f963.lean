-- Prove2me | Theorems.hex_43.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:22.518387+00:00
-- url     : https://prove2.me/theorems/43606c24-7792-5ca6-9aae-1fedd75b37cf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul of proj Pt eq 81c1b614f963: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul of proj Pt e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul of proj Pt eq 81c1b614f963 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul of proj Pt eq 81c1b614f963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L79-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L79-L107

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963 {z w : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (h : projPt z = projPt w) :
    ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ w = fun p => c p.1 * z p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«exists_smul_of_projPt_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_of_projPt_eq_81c1b614f963
