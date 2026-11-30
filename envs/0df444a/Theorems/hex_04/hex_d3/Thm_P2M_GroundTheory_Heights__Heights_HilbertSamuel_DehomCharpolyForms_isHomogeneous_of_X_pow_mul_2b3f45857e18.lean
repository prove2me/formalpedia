-- Prove2me | Theorems.hex_04.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_of_X_pow_mul_2b3f45857e18
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_of_X_pow_mul_2b3f45857e18
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:22.894265+00:00
-- url     : https://prove2.me/theorems/04d3ab7b-6c3f-5391-bbf6-099a5a0cf768
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous of X pow mul 2b3f45857e18: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous of X pow mul 2b3f45857e18 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous of X pow mul 2b3f45857e18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L82-L89

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_of_X_pow_mul_2b3f45857e18 {σ : Type*} {k : σ} {a d : ℕ} {H : MvPolynomial σ ℚ}
    (h : (X k ^ a * H).IsHomogeneous (a + d)) : H.IsHomogeneous d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«isHomogeneous_of_X_pow_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_of_X_pow_mul_2b3f45857e18
