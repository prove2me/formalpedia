-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.weight_inverse_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:24.550594+00:00
-- url     : https://prove2.me/submissions/07f012cf-9537-459f-91ed-a371aba7f6ea

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity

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
theorem _root_.solution (L : LevelData A r) : L.GG * L.ζi * L.ζbi * (L.ζ * L.GGi * L.GGi) = L.ζbi * L.GGi := by
  have h : L.ζbi * L.ζ = L.ζ * L.ζbi := L.fns_comm _ (by simp) _ (by simp)
  have h2 : L.GG * L.ζbi = L.ζbi * L.GG := L.fns_comm _ (by simp) _ (by simp)
  calc L.GG * L.ζi * L.ζbi * (L.ζ * L.GGi * L.GGi) = L.GG * L.ζi * (L.ζbi * L.ζ) * L.GGi * L.GGi := by
        simp only [mul_assoc]
    _ = L.GG * L.ζi * (L.ζ * L.ζbi) * L.GGi * L.GGi := by rw [h]
    _ = L.GG * (L.ζi * L.ζ) * L.ζbi * L.GGi * L.GGi := by simp only [mul_assoc]
    _ = L.GG * L.ζbi * L.GGi * L.GGi := by rw [L.ζi_ζ, mul_one]
    _ = L.ζbi * (L.GG * L.GGi) * L.GGi := by rw [h2]; simp only [mul_assoc]
    _ = L.ζbi * L.GGi := by rw [L.GG_GGi, mul_one]
end Formalism.FourierDecayAlt.P.TLA.M2
