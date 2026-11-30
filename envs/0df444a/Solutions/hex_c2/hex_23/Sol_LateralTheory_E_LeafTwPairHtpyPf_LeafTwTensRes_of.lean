-- Prove2me | solution 1 for LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensRes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:44.649138+00:00
-- url     : https://prove2.me/submissions/f38a48d4-aea0-49b1-bee2-8bcfa6a21403

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
import Theorems.hex_6c.hex_ae.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_res_isTwRes
import Theorems.hex_6a.hex_6d.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_res_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.ZModFlatnessFromBaerCriterion
namespace LateralTheory.E.LeafTwPairHtpyPf
theorem _root_.solution (h97 : TensTwRes) (hA : LeafInjSecInj) (hB : LeafInjFlatZMod) :
    LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensRes := by
  intro q _ i j T τ hτ
  exact h97 q i j (i + j) rfl (fun _ ζ => resGen i ζ) (fun _ ζ => resGen j ζ) (res_isTwRes q i) (res_isTwRes q j)
    (res_flat hA hB q j) τ hτ
end LateralTheory.E.LeafTwPairHtpyPf
