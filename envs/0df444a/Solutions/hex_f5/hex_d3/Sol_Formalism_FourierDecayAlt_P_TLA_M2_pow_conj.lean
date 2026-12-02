-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.pow_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:14:47.755796+00:00
-- url     : https://prove2.me/submissions/89799811-4738-4a39-820d-58b6f2e89b91

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {Wi W X s : SlopeTestRemainingChoices S A} (hWW : Wi * W = 1) (hs : Commute s W) (hX : Wi * X * W = X - s) (N : ℕ) :
    Wi ^ N * X * W ^ N = X - (N : ℂ) • s := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hs' : Wi * s * W = s := by rw [mul_assoc, hs.eq, ← mul_assoc, hWW, one_mul]
    calc Wi ^ (n + 1) * X * W ^ (n + 1) = Wi * (Wi ^ n * X * W ^ n) * W := by
          rw [pow_succ', pow_succ]; simp only [mul_assoc]
      _ = Wi * (X - (n : ℂ) • s) * W := by rw [ih]
      _ = Wi * X * W - (n : ℂ) • (Wi * s * W) := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      _ = X - ((n + 1 : ℕ) : ℂ) • s := by
          rw [hX, hs']; push_cast; rw [add_smul, one_smul]; abel
end Formalism.FourierDecayAlt.P.TLA.M2
