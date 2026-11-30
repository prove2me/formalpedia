-- Prove2me | Theorems.hex_38.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptNorm_map_intCast_72d658c166c4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptNorm_map_intCast_72d658c166c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:12.899661+00:00
-- url     : https://prove2.me/theorems/388e0879-6b5b-59c7-9d7b-9eb1f4e837f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel pt Norm map int Cast 72d658c166c4: P2 M Ground Theory Heights  Heights Hilbert Samuel pt Norm map int Cast 72d658c166c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel pt Norm map int Cast 72d658c166c4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel pt Norm map int Cast 72d658c166c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionSup.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionSup.lean#L25-L27

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptNorm_map_intCast_72d658c166c4 (m : ConeMetric ℂ (Ix κ)) (n : ℕ) (f : MvPolynomial (Ix κ) ℤ) (z : Ix κ → ℂ) :
    ptNorm m (RingHom.id ℂ) n (map (Int.castRingHom ℂ) f) z = ptNorm m (Int.castRingHom ℂ) n f z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ptNorm_map_intCast» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptNorm_map_intCast_72d658c166c4
