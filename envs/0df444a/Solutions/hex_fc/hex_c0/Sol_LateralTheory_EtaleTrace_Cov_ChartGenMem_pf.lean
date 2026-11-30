-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.ChartGenMem_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:27.51866+00:00
-- url     : https://prove2.me/submissions/e6e4dd19-7c5b-49d0-b28f-2a63c125ce46

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : ChartGenMem := by
  intro k _ X _ p N w i hi U hx φ hφ hη n hn f hf
  have e1 : chartMor i U hx φ = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι _ (MvPolynomial.X i) hx zero_lt_one := by
    rw [chartMor, Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp_assoc]; rfl
  have e2 : chartMor i U hx φ ⁻¹ᵁ Proj.basicOpen _ f =
      U.ι ⁻¹ᵁ X.basicOpen (φ (HomogeneousLocalization.Away.isLocalizationElem hx hf)) := by
    rw [e1, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen _ hx zero_lt_one hf hn, SpecMap_preimage_basicOpen,
      Scheme.Opens.toSpecΓ_preimage_basicOpen]
    rfl
  rw [e2]
  change genericPoint X ∈ X.basicOpen _ ↔ _
  rw [Scheme.mem_basicOpen _ _ _ hη]
  have h' : (@algebraMap (X.presheaf.stalk (genericPoint X)) X.functionField CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra X (genericPoint X)))
      (X.presheaf.germ U _ hη (φ (HomogeneousLocalization.Away.isLocalizationElem hx hf))) =
        eval₂ (kHom p) w f / w i ^ n := by
    have h := hφ (genericPoint X) hη n (f ^ 1) (by simpa using hf)
    exact h.trans (by rw [pow_one])
  rw [isUnit_iff_ne_zero, ← (@algebraMap (X.presheaf.stalk (genericPoint X)) X.functionField CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra X (genericPoint X))).injective.ne_iff,
    map_zero, h']
  simp [hi]
end LateralTheory.EtaleTrace.Cov
