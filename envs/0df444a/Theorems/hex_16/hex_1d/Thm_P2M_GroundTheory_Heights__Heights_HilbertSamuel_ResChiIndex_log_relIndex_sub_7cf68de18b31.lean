-- Prove2me | Theorems.hex_16.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_log_relIndex_sub_7cf68de18b31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_log_relIndex_sub_7cf68de18b31
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:10.437616+00:00
-- url     : https://prove2.me/theorems/161d18b9-a660-5567-8f9e-77099961be04
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index log rel Index sub 7cf68de18b31: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index log rel Index sub 7cf68de18b31
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index log rel Index sub 7cf68de18b31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index log rel Index sub 7cf68de18b31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiIndexLattice.lean#L25-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiIndexLattice.lean#L25-L109

import Mathlib
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
noncomputable section
open Module
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_log_relIndex_sub_7cf68de18b31 {r : ℕ} {e e' : Fin r → Ω} (he : LinearIndependent ℤ e) (he' : LinearIndependent ℤ e')
    (T : Matrix (Fin r) (Fin r) ℚ) (hT : ∀ k, e' k = ∑ l, (T k l : Ω) * e l) (hdet : T.det ≠ 0) :
    Real.log ((Submodule.span ℤ (Set.range e)).toAddSubgroup.relIndex
        (Submodule.span ℤ (Set.range e')).toAddSubgroup) -
      Real.log ((Submodule.span ℤ (Set.range e')).toAddSubgroup.relIndex
        (Submodule.span ℤ (Set.range e)).toAddSubgroup) =
      -Real.log |(T.det : ℝ)| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«log_relIndex_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_log_relIndex_sub_7cf68de18b31
