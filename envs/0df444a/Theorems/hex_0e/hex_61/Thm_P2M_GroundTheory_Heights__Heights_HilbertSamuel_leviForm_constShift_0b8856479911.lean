-- Prove2me | Theorems.hex_0e.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_constShift_0b8856479911
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_constShift_0b8856479911
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:03.327989+00:00
-- url     : https://prove2.me/theorems/0e61e739-c0ee-5f73-a2be-47b5032dd8c3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form const Shift 0b8856479911: P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form const Shift 0b8856479911
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form const Shift 0b8856479911 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form const Shift 0b8856479911 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L38-L58

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_constShift_0b8856479911 (A : HermLine ι) (η : ℝ) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (w : (Σ k, ι k) → ℂ) :
    leviForm (fun x => Real.log ((HermLine.constShift A η).h x)) z w =
      leviForm (fun x => Real.log (A.h x)) z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«leviForm_constShift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_constShift_0b8856479911
