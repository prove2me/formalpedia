-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.pull_of_isImmersion_of_compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:35.50448+00:00
-- url     : https://prove2.me/submissions/00ac0679-7872-43b9-8d53-78622e9cc0f8

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
variable {L : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (f : Y ⟶ X) [IsImmersion f]
    [CompactSpace Y] : IsAmpleLB (L.pull f) := by
  refine ⟨LB.isLB_pull h.isLB f, inferInstance, fun y => ?_⟩
  obtain ⟨n, hn, s, hs, hle, ha⟩ := h.exists_affine_le (x := f y) (U := f.coborderRange)
    (subset_coborder ⟨y, rfl⟩)
  have e := nonzeroLocus_secPowPull s f
  refine ⟨n, hn, secPowPull s f, e.ge hs, ?_⟩
  have h₁ := (ha.preimage_of_isOpenImmersion f.coborderRange.ι
    (hle.trans f.coborderRange.opensRange_ι.ge)).preimage f.liftCoborder
  rwa [← Scheme.Hom.comp_preimage, f.liftCoborder_ι, ← e] at h₁
end IsAmpleLB
end GlobalTheory
