-- Prove2me | Theorems.hex_30.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:20.483324+00:00
-- url     : https://prove2.me/theorems/30fe8e7d-5e59-5675-be28-cbe7cf48f0c3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound Killed At mono fdf781e0bf69: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound Killed At mono fdf781e0bf69
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound Killed At mono fdf781e0bf69 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound Killed At mono fdf781e0bf69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L131-L141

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69 {R : Subalgebra ℤ Ω} {y : (Σ k, ι k) → Ω} {c0 : ∀ k, ι k} {k0 : K} {c : ∀ k, ι k}
    {d : K → ℕ} {N N' : ℕ} {v : Ω} (h : KilledAt R y c0 k0 c d N v) (hN : N ≤ N') :
    KilledAt R y c0 k0 c d N' v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«KilledAt».«mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
