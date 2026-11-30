-- Prove2me | Theorems.hex_3a.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_prod_chart_32b1ddb66ec2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_prod_chart_32b1ddb66ec2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:28.824045+00:00
-- url     : https://prove2.me/theorems/3aa485af-a0cb-4363-8258-43e333f0dd77
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound prod chart 32b1ddb66ec2: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound prod chart 32b1ddb66ec2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound prod chart 32b1ddb66ec2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound prod chart 32b1ddb66ec2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L72-L80

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [DecidableEq K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_prod_chart_32b1ddb66ec2 (z : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (N : ℕ) :
    ∏ p : Σ k, ι k, z p ^ (if c p.1 = p.2 then N else 0) = (∏ k, z ⟨k, c k⟩) ^ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«prod_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_prod_chart_32b1ddb66ec2
