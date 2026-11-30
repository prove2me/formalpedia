-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:06.409607+00:00
-- url     : https://prove2.me/submissions/25195b16-0986-4493-b922-9a56ab6792fb

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_75.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChart
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_a9.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRadicalBaseChange
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar ptsIntegral ptsIntegralAt pot)
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {n d : ℕ} {P : Ideal (MRing (PBlk n))} (hP : IsArithVar P d) :
    (complexFibreIdeal P).IsRadical := by
  have hprime : (ObjectsChow.genericIdeal P).IsPrime :=
    (ObjectsChow.GenericFibreIdeal.proof n d P hP).1.isPrime
  have hcomp : (MvPolynomial.map (algebraMap ℚ ℂ)).comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (MvPolynomial.map (Int.castRingHom ℂ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℂ) := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map,
      (RingHom.ext_int _ _ : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ)]
  have hmap : complexFibreIdeal P =
      (ObjectsChow.genericIdeal P).map (MvPolynomial.map (algebraMap ℚ ℂ)) := by
    rw [complexFibreIdeal, ObjectsChow.genericIdeal, Ideal.map_map, hcomp]
  rw [hmap]
  exact RadicalBaseChange.proof ℚ ℂ (algebraMap ℚ ℂ) (Fin n) _ hprime.isRadical
end GroundTheory.Heights₂.Heights
