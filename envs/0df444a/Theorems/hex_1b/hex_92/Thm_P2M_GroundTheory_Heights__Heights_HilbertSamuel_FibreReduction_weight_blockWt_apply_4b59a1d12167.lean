-- Prove2me | Theorems.hex_1b.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_weight_blockWt_apply_4b59a1d12167
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_weight_blockWt_apply_4b59a1d12167
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:11.741535+00:00
-- url     : https://prove2.me/theorems/1b928885-d883-5782-86b8-54955b7002cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction weight block Wt apply 4b59a1d12167: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction weight block Wt apply 4b59a1d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction weight block Wt apply 4b59a1d12167 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction weight block Wt apply 4b59a1d12167 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L25-L33

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_weight_blockWt_apply_4b59a1d12167 (d : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight blockWt d k = ∑ i, d ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«weight_blockWt_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_weight_blockWt_apply_4b59a1d12167
