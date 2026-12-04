-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermFibreKernels.bz_btOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:43:09.889484+00:00
-- url     : https://prove2.me/submissions/fb582fa5-5c5e-4917-87f7-9cf63ef74742

import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Definitions.hex_69.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FmSmulLeft
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_64.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLoc
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermFibreKernels
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Formalism.FourierDecayAlt.P.GermRealisation Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.FourierDecayAlt.P.GermFibreKernels
theorem _root_.solution (s : ℕ) (hs : s ≠ 0) (dl : ℝ) (Vec : C.LPt → H) (h : C.LPt) (z : ℂ) (hz : z ≠ 0) :
    bz s (btOf s dl Vec h) z = (((√dl)⁻¹ : ℝ) : ℂ) • Vec (h ++ [(s, z)]) := by
  unfold bz btOf
  rw [if_neg hz, smul_smul, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀, one_mul]
  have : (0 : ℝ) < ‖z‖ ^ (s - 1) := pow_pos (norm_pos_iff.mpr hz) _
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  positivity
end Formalism.FourierDecayAlt.P.GermFibreKernels
