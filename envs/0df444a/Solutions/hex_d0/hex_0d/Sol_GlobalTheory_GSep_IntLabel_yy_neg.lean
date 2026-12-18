-- Prove2me | solution 1 for GlobalTheory.GSep.IntLabel.yy_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:50:12.189926+00:00
-- url     : https://prove2.me/submissions/48713bdb-3457-494d-833f-eadacfbab9c3

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateOfClassZeroDividingStatement
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberDividingLabelClassZeroStatement
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZero
import Theorems.hex_6a.hex_fa.Thm_GlobalTheory_GSep_IntLabel_yy_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.IntLabel
variable {G X : Type} [AddCommGroup G] [AddCommGroup X] {N : ℕ} {Y : G → X → Prop}
namespace GlobalTheory.GSep.IntLabel
theorem _root_.solution (h1 : ∀ a, ∃ mu, Y a mu) (h3 : ∀ a mu mu', Y a mu → (Y a mu' ↔ CongMod N mu' mu))
    (h4 : ∀ a a' mu mu', Y a mu → Y a' mu' → Y (a + a') (mu + mu')) {a : G} {mu : X} (ha : Y a mu) :
    Y (-a) (-mu) := by
  obtain ⟨mu', h'⟩ := h1 (-a)
  have h0 := h4 a (-a) mu mu' ha h'
  rw [add_neg_cancel] at h0
  have hc := (h3 0 0 (mu + mu') (yy_zero h1 h3 h4)).1 h0
  refine (h3 (-a) mu' (-mu) h').2 ?_
  obtain ⟨w, hw⟩ := hc
  rw [zero_add] at hw
  refine ⟨-w, ?_⟩
  rw [smul_neg, ← hw]
  abel
end GlobalTheory.GSep.IntLabel
