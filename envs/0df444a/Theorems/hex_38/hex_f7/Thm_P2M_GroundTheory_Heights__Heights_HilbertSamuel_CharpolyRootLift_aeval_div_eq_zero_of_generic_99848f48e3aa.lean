-- Prove2me | Theorems.hex_38.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:21.011553+00:00
-- url     : https://prove2.me/theorems/38f73375-5b30-515e-ba3f-b2f06141eb27
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift aeval div eq zero of generic 99848f48e3aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift aeval div eq zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift aeval div eq zero of generic 99848f48e3aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift aeval div eq zero of generic 99848f48e3aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L110-L119

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) {G : MvPolynomial (Fin (D + 1)) ℚ} (hG : aeval (fun k => l k / l a) G = 0)
    (K : Type) [Field K] [CharZero K] (y : Fin (D + 1) → K) (hy : y a ≠ 0) :
    aeval (fun k => y k / y a) G = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«aeval_div_eq_zero_of_generic» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa
