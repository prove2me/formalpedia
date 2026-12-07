-- Prove2me | solution 1 for GlobalTheory.BcUnique.famAtlas_symm_appendV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:30:22.658517+00:00
-- url     : https://prove2.me/submissions/15e440a7-1573-4036-9385-2ec2bfbf1400

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_e5.hex_be.Thm_GlobalTheory_BcUnique_famAtlas_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.BcUnique
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (j : A.ι) (k : sphere.ι)
namespace GlobalTheory.BcUnique
theorem _root_.solution (v : V n) (s : V 1) : ((famAtlas A).e (j, k)).symm (appendV n 1 (v, s)) =
    ((A.e j).symm v, (sphere.e k).symm s) := by
  rw [famAtlas_symm, ContinuousLinearEquiv.symm_apply_apply]
end GlobalTheory.BcUnique
