-- Prove2me | solution 1 for GlobalTheory.HTLat.isAlt_pairT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:44.065329+00:00
-- url     : https://prove2.me/submissions/831584cd-c983-4bc7-bf9a-35c0b5aa301d

import Mathlib
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerIdealCompOfSurjective
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Theorems.hex_5d.hex_1e.Thm_GlobalTheory_HTLat_weil_self
import Theorems.hex_51.hex_66.Thm_GlobalTheory_HTLat_lev_weilT
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C))
variable {A} {k : ℕ}
variable (p : ℕ) [Fact p.Prime]
variable (A)
variable {p}
namespace GlobalTheory.HTLat
theorem _root_.solution (ε : Eps p C) : (pairT A ε).IsAlt := by
  intro s
  have h0 : weilT A p s s = 0 := Tate.ext fun n => by
    rw [lev_weilT, Tate.lev_zero, weil_self (one_le_ppow p n) (s.lev_pow n)]
  have e : pairT A ε s s = ε.equiv.symm (weilT A p s s) := rfl
  rw [e, h0, map_zero]
end GlobalTheory.HTLat
