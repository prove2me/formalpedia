-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_sub_eq_6a2eaaa43241
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:51:18.003975+00:00
-- url     : https://prove2.me/submissions/61cbc4a3-23a8-4516-8a5a-be430c561c97

import Mathlib
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Theorems.hex_75.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_sub_eq_mul_61e8e78b7cc3
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {N : ℕ} {Ω : Type} [Field Ω] [Algebra S Ω] {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.SubSystem S x Ω) (I : Kleiman.Chart x) (b : ℕ) :
    (Q.pow b).sub I = Q.sub I ^ b := by
  induction b with
  | zero =>
    obtain ⟨i, hi⟩ := I.2.1
    change Kleiman.twistMod S x 0 I = _
    rw [Kleiman.twistMod_eq_span 0 I hi, zpow_zero, pow_zero, Submodule.one_eq_span]
  | succ b ih =>
    change ((Q.pow b).twist Q).sub I = _
    rw [twist_sub_eq_mul, ih, pow_succ']
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
