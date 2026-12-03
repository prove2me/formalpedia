-- Prove2me | Theorems.hex_05.hex_1d.Thm_UpperTheory_Reformulated_B_TransposeInverseTheta_conj_left
-- name    : UpperTheory.Reformulated.B.TransposeInverseTheta.conj_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:04.576164+00:00
-- url     : https://prove2.me/theorems/051d1c3c-b971-529b-8255-d35cd3a854a1
-- title:
--   Transpose Inverse Theta: conj left
-- statement:
--   The Transpose Inverse Theta construction uses the conj left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L150-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L150-L162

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

theorem UpperTheory.Reformulated.B.TransposeInverseTheta.conj_left :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ} (h : GL (Fin m) R) (r : G →* UpperTheory.Reformulated.B.TransposeInverseTheta.GG m R)
      (g : G),
      ((UpperTheory.Reformulated.B.TransposeInverseTheta.conjBy h r : G → UpperTheory.Reformulated.B.TransposeInverseTheta.GG m R) g).left =
        h * ((r : G → UpperTheory.Reformulated.B.TransposeInverseTheta.GG m R) g).left *
          ((UpperTheory.Reformulated.B.TransposeInverseTheta.sgnAct m R : ℤˣ → MulAut (GL (Fin m) R)) ((r : G → UpperTheory.Reformulated.B.TransposeInverseTheta.GG m R) g).right :
              GL (Fin m) R → GL (Fin m) R)
            h⁻¹ := by sorry
