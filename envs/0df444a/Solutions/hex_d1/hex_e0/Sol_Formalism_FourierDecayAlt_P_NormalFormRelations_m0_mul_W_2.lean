-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.m0_mul_W
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:44.593256+00:00
-- url     : https://prove2.me/submissions/431950b9-6778-479d-b160-b20f6d3935af

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi
import Theorems.hex_de.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cW
import Theorems.hex_53.hex_cc.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nabs_alt_alt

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
theorem _root_.solution (Y c : ℂ) : (L.m0 Y - c • (L.ζbi * L.GGi)) * (L.ζ * L.ζb * L.GGi) =
    (L.ζ * L.ζb * L.GGi) * (L.m0 Y - (c + L.TT) • (L.ζbi * L.GGi)) := by
  have h1 := (cl_comm L (Subring.mul_mem _ (cζ L) (cGGi L)) (cW L)).eq
  have h2 := (cl_comm L (Subring.mul_mem _ (cζbi L) (cGGi L)) (cW L)).eq
  simp only [LevelData.m0, ← Algebra.smul_def, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    nabs_alt_alt, h1, h2, mul_add, add_smul]
  abel
end Formalism.FourierDecayAlt.P.NormalFormRelations
