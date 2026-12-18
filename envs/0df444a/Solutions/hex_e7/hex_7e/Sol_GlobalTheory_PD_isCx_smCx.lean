-- Prove2me | solution 1 for GlobalTheory.PD.isCx_smCx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:13:39.964034+00:00
-- url     : https://prove2.me/submissions/75bafdc5-27f7-4e29-bb39-28b2db75e417

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_11.hex_e6.Thm_GlobalTheory_CxForm_HolAtlas_isDga
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory.CechDR GlobalTheory.CxForm GlobalTheory.CxPts
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ContDiff
open GlobalTheory GlobalTheory.PD
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable {A}
variable (A)
namespace GlobalTheory.PD
theorem _root_.solution (p : ℕ) : (smCx A p).IsCx := by
  intro m α hα
  refine ⟨?_, (A.isDga).d_d α⟩
  rcases lt_or_ge m 0 with hm | hm
  · rw [smCx_C_neg hm, Submodule.mem_bot] at hα
    rw [hα, map_zero]
    exact zero_mem _
  · lift m to ℕ using hm
    rw [mem_smCx_C_nat] at hα
    exact (mem_smCx_C_nat (k := m + 1)).2 ⟨hα.1.dExt, hα.2.dExt⟩
end GlobalTheory.PD
