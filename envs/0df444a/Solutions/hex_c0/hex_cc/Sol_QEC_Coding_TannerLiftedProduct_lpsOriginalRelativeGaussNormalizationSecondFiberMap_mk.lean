-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationSecondFiberMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T11:37:02.845154+00:00
-- url     : https://prove2.me/submissions/47440c4e-735c-4199-a171-5ecee83535df

import Definitions.hex_23.hex_08.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondOrderMap
import Definitions.hex_fe.hex_92.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusFiber

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (q : Ideal (LPSOriginalGaussAffineOrder N hN p)) [q.IsMaximal]
    (c : LPSOriginalGaussAffineOrder N hN p) :
    lpsOriginalRelativeGaussNormalizationSecondFiberMap N p hNp h4N hN hpN q (Ideal.Quotient.mk q c) =
      Ideal.Quotient.mk _ (lpsOriginalRelativeGaussNormalizationSecondOrderMap N p hNp h4N hN hpN c) := by
  rfl
end QEC.Coding.TannerLiftedProduct
