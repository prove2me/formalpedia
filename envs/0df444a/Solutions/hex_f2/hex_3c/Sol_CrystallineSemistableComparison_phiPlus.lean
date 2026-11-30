-- Prove2me | solution 1 for CrystallineSemistableComparison.phiPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:54.399755+00:00
-- url     : https://prove2.me/submissions/979baf43-be3f-447b-b734-2beadd2a5d48

import Mathlib
import Definitions.hex_f1.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_FirstChernClassUnique
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast
import Definitions.hex_66.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_Imports
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Theorems.hex_53.hex_ca.Thm_CrystallineSemistableComparison_plus_cup
import Theorems.hex_91.hex_ff.Thm_CrystallineSemistableComparison_plus_one
import Theorems.hex_a9.hex_3c.Thm_CrystallineSemistableComparison_pairing_first_chern_value
import Theorems.hex_5c.hex_cd.Thm_CrystallineSemistableComparison_cC_inj
import Theorems.hex_3f.hex_cb.Thm_CrystallineSemistableComparison_cC_toV
import Theorems.hex_21.hex_cc.Thm_CrystallineSemistableComparison_inj
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_08.hex_0f.Thm_P2M_CrystallineSemistableComparison_pre__900d60993376
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R} {C : PerC R} {I : Iso l K C.K₀} {β : BMap G D} {β₁ : BPhi β}
variable (hF : R.Facts) (hC : C.Facts) (Fm : FMap G C I D β₁.pull) (hL : D.Laws G) (E : EMap G D)
  {X : XEnd I} {Y : XMid D X}
namespace CrystallineSemistableComparison
theorem _root_.solution : ProductClassComparison := by
  intro l _ K R G C I D X Y hF hC hE hL E β β₁ κ Fm HX
  obtain ⟨P, -, hP⟩ := pre' l K R G D hF hE hL E β κ
  refine ⟨crys hF hC Fm hL E hE (fun M n hM => cC_inj hF hC Fm hL E hE κ inj P hP M n hM), ?_⟩
  refine ⟨fun M hM i j x y z hz m m' b b' f => ?_, fun M hM v y hv hy f => ?_,
    fun M hM L v y hv hy f => ?_⟩
  · show cC hF hC Fm hL E M (i + j) (M.toV _ z) f = ∑ s, ∑ s', cC hF hC Fm hL E M i (M.toV _ x) (b.coord s) *
      cC hF hC Fm hL E M j (M.toV _ y) (b'.coord s') * C.k (f (X.cupD M i j (b s) (b' s')))
    simp only [cC_toV hF hC Fm hL E hM (a0 hL M hM)]
    exact plus_cup hF hC Fm hL E HX hM _ x y z hz b b' f
  · show cC hF hC Fm hL E M 0 (M.toV 0 v) f = C.k (f y)
    rw [cC_toV hF hC Fm hL E hM (a0 hL M hM)]
    exact plus_one hF hC Fm hL E HX hM _ v y hv hy f
  · show (l : C.C) ^ Fm.k * C.c R.t * cC hF hC Fm hL E M 2 (M.toV 2 v) f = C.k (f y)
    rw [cC_toV hF hC Fm hL E hM (a0 hL M hM)]
    exact pairing_first_chern_value hF hC Fm E HX hM _ L v y hv hy f
end CrystallineSemistableComparison
