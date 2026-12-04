-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.struct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:53.167875+00:00
-- url     : https://prove2.me/submissions/c00f84ad-d43a-467e-a254-34ed3ac8caaf

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_6c.hex_9a.Thm_CrystallineSemistableComparison_B_uJ_th
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) (n : ℕ) (x : OK l K) :
    Mid.κm r n x = B.uJ true (PAlg.base l) n ((PAlg.base l).oC (PreTilt.untilt (r.s (r.ρ x)))) := by
  have h1 : Wc.res l r.k n (r.ρ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (WittVector.teichmuller l (r.ρ x))) := by
    rw [← Wc.res_coeff]; simp
  have h2 : r.w (WittVector.teichmuller l (r.ρ x)) =
      algebraMap (Ainf l) (Acris l) (WittVector.teichmuller l (r.s (r.ρ x))) := by
    simp [Res.w, WittVector.map_teichmuller]
  have h3 : PreTilt.untilt (r.s (r.ρ x)) = theta0 l (WittVector.teichmuller l (r.s (r.ρ x))) :=
    (WittVector.fontaineTheta_teichmuller _).symm
  rw [h3, PAlg.oC_theta0, B.uJ_th, ← PAlg.cris_algebraMap, ← h2]
  simp only [Mid.κm, RingHom.comp_apply, h1]
  rfl
end CrystallineSemistableComparison.Pb.G3
