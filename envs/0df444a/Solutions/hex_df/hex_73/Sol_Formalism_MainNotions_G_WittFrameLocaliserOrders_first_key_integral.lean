-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.first_key_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:36.361401+00:00
-- url     : https://prove2.me/submissions/7191487f-2524-4ad6-a98b-63fbe2f48262

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_97.hex_ca.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_det_map
import Theorems.hex_1b.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_map_mem_integral
import Theorems.hex_d5.hex_4c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_congr
import Theorems.hex_ab.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_integral_primal_variable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ) (c : Fin k) :
    InA (firstKeyMinor p O Fr hrk g s c) := by
  have h : firstKeyMinor p O Fr hrk g s c = MvPolynomial.map (algebraMap O (KK O))
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => twistedRowIntegral p O g s (Fin.castLE hrk i)) (twistedRowIntegral p O g s c)
        (Matrix.of fun l i : Fin r => twistedRowIntegral p O g (Arow Fr s l.val) (Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val)
        (fun l => twistedRowIntegral p O g (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val)).det := by
    rw [keyMatrix_det_map]
    unfold firstKeyMinor
    refine congrArg Matrix.det (keyMatrix_congr (funext fun i => (map_integral_primal_variable g s _).symm) (map_integral_primal_variable g s c).symm
      (Matrix.ext fun l i => ?_) (funext fun l => ?_))
    · show _ = MvPolynomial.map (algebraMap O (KK O))
        (twistedRowIntegral p O g (Arow Fr s l.val) (Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val)
      rw [map_pow, map_integral_primal_variable]
      rfl
    · rw [map_pow, map_integral_primal_variable]
  rw [h]
  exact integral_map_mem_integral _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
