-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.phi_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:18.347806+00:00
-- url     : https://prove2.me/submissions/7a0791f6-1f72-420b-97b4-3282a4e88873

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) : L.ζ * L.ζbi * L.GGi * (L.TT • L.ζi) = L.TT • (L.ζbi * L.GGi) := by
  have h1 : L.GGi * L.ζi = L.ζi * L.GGi := L.fns_comm _ (by simp) _ (by simp)
  have h2 : L.ζbi * L.ζi = L.ζi * L.ζbi := L.fns_comm _ (by simp) _ (by simp)
  rw [mul_smul_comm]
  congr 1
  calc L.ζ * L.ζbi * L.GGi * L.ζi = L.ζ * L.ζbi * (L.GGi * L.ζi) := by simp only [mul_assoc]
    _ = L.ζ * L.ζbi * (L.ζi * L.GGi) := by rw [h1]
    _ = L.ζ * (L.ζbi * L.ζi) * L.GGi := by simp only [mul_assoc]
    _ = L.ζ * (L.ζi * L.ζbi) * L.GGi := by rw [h2]
    _ = L.ζbi * L.GGi := by rw [← mul_assoc L.ζ, L.ζ_ζi, one_mul]
end Formalism.FourierDecayAlt.P.TLA.M2
