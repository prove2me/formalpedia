-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.start_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:54:09.732448+00:00
-- url     : https://prove2.me/submissions/9313120d-8103-4efb-a9d1-19bf25c81349

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_1c.hex_0e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_lift0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
omit [StarModule ℂ A] [StarModule ℂ A']
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : SRel A A'} (hR : R.InvClosed) {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {st : Start A} {st' : Start A'} (hs : IsLevelStart L st) (hs' : IsLevelStart L' st') (hq : st.q = st'.q)
    (hi : st.inv = st'.inv) (hQ : ∀ Y, star Y = Y → (R.mat (Fin 2)).r (st.QQ Y) (st'.QQ Y)) :
    FrRel R st.inv (st.frame : FrameData S A) (st'.frame : FrameData S A') := by
  have hx : ∀ Y, star Y = Y → R.r (st.x Y) (st'.x Y) := fun Y hY => by
    have e : st.x Y = L.GGi * st.QQ Y 1 1 := by rw [hs.tau, ← mul_assoc, L.GGi_GG, one_mul]
    have e' : st'.x Y = L'.GGi * st'.QQ Y 1 1 := by rw [hs'.tau, ← mul_assoc, L'.GGi_GG, one_mul]
    rw [e, e']; exact R.mul hL.GGi (hQ Y hY 1 1)
  have o := (R.mat (Ix S)).one
  exact ⟨hi, subset_rfl, hq, rfl, fun Y hY => SRel.lift0 (hQ Y hY), o, o, fun Y hY => SRel.io (hx Y hY),
    fun Y hY hI => SRel.io (hR _ _ _ _ (hx Y hY) (hs.x_xi Y hI).1 (hs.x_xi Y hI).2 (hs'.x_xi Y (hi ▸ hI)).1
      (hs'.x_xi Y (hi ▸ hI)).2), o, o⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
