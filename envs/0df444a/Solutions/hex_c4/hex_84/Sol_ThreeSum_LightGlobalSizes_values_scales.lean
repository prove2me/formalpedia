-- Prove2me | solution 1 for ThreeSum.LightGlobalSizes.values_scales
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:45:19.203783+00:00
-- url     : https://prove2.me/submissions/25de8b2b-3502-4b67-9709-34cd3c5410af

import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_f5.hex_6d.Def_Submission_ThreeSum_LightSmallDivide
import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Definitions.hex_4f.hex_6a.Def_Submission_ThreeSumApsp_Lang_Lib_Sqrt
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_e7.hex_f6.Def_Submission_ThreeSum_LightGlobalSizes
import Theorems.hex_ac.hex_7b.Thm_ThreeSum_LightGlobalSizes_localCount_pow
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices



set_option autoImplicit false
open ThreeSum ThreeSum.LightGlobalSizes
set_option maxHeartbeats 1000000
open Light LocalCoverBounds
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightGlobalSizes
theorem _root_.solution (n : ℕ) :
    values (localCount n) (Scales.localRadix n) (Scales.blockCount (Scales.inputBits n)) (Scales.mu n) =
      [(Scales.typedOutputs n : ℤ),Scales.radix n,BandScales.bandRoot n,
        BandScales.bandDivisor n,BandScales.bandSize n] := by
  simp only [values,root,localCount_pow,divisor,band,numerator,
    Scales.radix,BandScales.bandRoot,BandScales.bandDivisor,BandScales.bandSize,Nat.ceilDiv_eq_add_pred_div]
end ThreeSum.LightGlobalSizes
