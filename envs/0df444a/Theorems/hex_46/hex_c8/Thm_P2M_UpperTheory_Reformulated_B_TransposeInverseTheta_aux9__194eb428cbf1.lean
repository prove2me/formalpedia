-- Prove2me | Theorems.hex_46.hex_c8.Thm_P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux9__194eb428cbf1
-- name    : P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux9__194eb428cbf1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T21:30:23.078186+00:00
-- url     : https://prove2.me/theorems/46c8e057-4b29-426f-94ac-ab710bafc9ee
-- title:
--   P2 M Upper Theory Reformulated B Transpose Inverse Theta aux9  194eb428cbf1: P2 M Upper Theory Reformulated B Transpose Inverse Theta aux9  194eb428cbf1
-- statement:
--   The P2 M Upper Theory Reformulated B Transpose Inverse Theta aux9  194eb428cbf1 construction uses the P2 M Upper Theory Reformulated B Transpose Inverse Theta aux9  194eb428cbf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L84-L92

import Mathlib
import Definitions.hex_6f.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransposeInverseTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux9__194eb428cbf1.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.TransposeInverseTheta.theta (g * h) = UpperTheory.Reformulated.B.TransposeInverseTheta.theta g * UpperTheory.Reformulated.B.TransposeInverseTheta.theta h := by sorry

alias «UpperTheory».«Reformulated».«B».«TransposeInverseTheta».«aux9».«» := P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux9__194eb428cbf1
