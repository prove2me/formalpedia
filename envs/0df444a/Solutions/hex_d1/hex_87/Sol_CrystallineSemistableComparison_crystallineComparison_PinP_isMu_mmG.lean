-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.PinP.isMu_mmG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:34:23.114263+00:00
-- url     : https://prove2.me/submissions/d5418c2c-dff6-415c-b7b8-3d673651303e

import Definitions.hex_14.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
import Definitions.hex_dd.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
import Theorems.hex_73.hex_62.Thm_CrystallineSemistableComparison_crystallineComparison_PinP_isMuG
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.crystallineComparison.PinP
theorem _root_.solution (r : Res l K) (M : Model l K) (n : ℕ) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N) :
    IsMu r M n N (mm r M n hT) :=
  isMuG (B.schFn M.p) (b₀ := Wc.bs l r.k n) (b₁ := B.bs l true n) (h₀ := rfl) (h₁ := rfl) (Pb.Mid.wn r n) (l ^ N) _
    (Pb.Mid.mIn r M n hT) (Pb.Mid.wn_mk r n) (fun _ => rfl) (fun _ _ => rfl) (fun B₀ y φ hφ =>
      congrArg (fun g => (B.schFn M.p).Pt.map (CommRingCat.ofHom g) y.1.2)
        (RingHom.ext fun x => (Pb.Mid.frbN_apply _ N x).trans (hφ x).symm))
end CrystallineSemistableComparison.crystallineComparison.PinP
