-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:00.482237+00:00
-- url     : https://prove2.me/submissions/68069238-a269-4244-866d-a0edac4d8b7e

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38
import Theorems.hex_2d.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_b_49eb7baf2e25
import Theorems.hex_74.hex_1d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
omit [StarRing A]
variable (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution : L.ζbi * L.GG * (L.ζb * L.ζi * L.GGi) = L.ζi := by
  have h1 := (cl_comm L (cGG L) (Subring.mul_mem _ (cζb L) (cζi L))).eq
  calc L.ζbi * L.GG * (L.ζb * L.ζi * L.GGi) = L.ζbi * (L.GG * (L.ζb * L.ζi)) * L.GGi := by simp only [mul_assoc]
    _ = L.ζbi * L.ζb * L.ζi * (L.GG * L.GGi) := by rw [h1]; simp only [mul_assoc]
    _ = L.ζi := by rw [L.ζbi_ζb, L.GG_GGi, one_mul, mul_one]
end Formalism.FourierDecayAlt.P.NormalFormRelations
