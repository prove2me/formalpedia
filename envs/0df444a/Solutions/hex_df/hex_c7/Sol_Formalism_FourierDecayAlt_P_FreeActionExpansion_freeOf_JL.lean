-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FreeActionExpansion.freeOf_JL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:18:46.5419+00:00
-- url     : https://prove2.me/submissions/a457a2ac-11ef-426a-b230-fb1a040133be

import Definitions.hex_c5.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionUpdateSums
import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Theorems.hex_ff.hex_ea.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_J_lift
import Theorems.hex_20.hex_ed.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_freeOf_one
import Theorems.hex_61.hex_92.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_freeOf_io
import Theorems.hex_0a.hex_2c.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_freeOf_mul
import Theorems.hex_ad.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_free
import Theorems.hex_1b.hex_e7.Thm_Formalism_FourierDecayAlt_P_Wd6_ins_free
import Theorems.hex_4d.hex_aa.Thm_Formalism_FourierDecayAlt_P_Wd7_ins_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FreeActionExpansion
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
open scoped Matrix
variable {A S : Type} [Ring A] [Algebra ℂ A] [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.FreeActionExpansion
theorem _root_.solution (a : S) : ∀ L : List (Letter ℂ S), (∀ l ∈ L, l.plus = true) →
    a ∉ L.map Letter.intersection_update_fsHerm_neg_one → FreeOf a (JL L : SlopeTestRemainingChoices S A) := by
  intro L
  induction L with
  | nil => intro _ _; exact freeOf_one a
  | cons l L ih =>
    intro hL ha
    rw [List.map_cons, List.mem_cons, not_or] at ha
    have hpl : l.plus = true := hL l (by simp)
    simp only [JL, hpl, if_true, J_lift]
    refine freeOf_mul (Formalism.FourierDecayAlt.P.Wd1.ins_free ha.1 _ fun i j => freeOf_io a _) (ih ?_ ha.2)
    exact fun l' h => hL l' (by simp [h])
end Formalism.FourierDecayAlt.P.FreeActionExpansion
