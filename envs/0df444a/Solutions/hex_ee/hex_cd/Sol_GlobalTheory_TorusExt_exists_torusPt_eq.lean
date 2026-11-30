-- Prove2me | solution 1 for GlobalTheory.TorusExt.exists_torusPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:50.766159+00:00
-- url     : https://prove2.me/submissions/20a5c246-5d99-4e71-8155-e29684cc76ec

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_34.hex_e5.Thm_GlobalTheory_TorusExt_torusPt_b
import Theorems.hex_31.hex_06.Thm_GlobalTheory_TorusExt_torusPt_val
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.TorusExt
theorem _root_.solution {g : GtPtF D F} (hb : g.b = 1) :
    ∃ t : Multiplicative D.X →* Fˣ, g = torusPt D F (Additive.ofMul t) := by
  obtain ⟨y, J, hJ⟩ := exists_good_chart D F
  have C : IsCub (th D (T := TF (R := R) F) y J) := isCub_cubV D.cub hJ
  refine ⟨MonoidHom.mk' (fun χ => (stalkUnits (F := F) y).symm (charVal g χ.toAdd y J)) fun χ χ' => ?_,
    gt_ext_val_at (hb.trans (torusPt_b _).symm) hJ fun χ =>
      ((torusPt_val _ χ hJ).trans ((stalkUnits (F := F) y).apply_symm_apply _)).symm⟩
  have e := charVal_add g hJ χ.toAdd χ'.toAdd
  rw [hb, C.face₃, _root_.mul_one] at e
  exact (congrArg (stalkUnits (F := F) y).symm e).trans (map_mul (stalkUnits (F := F) y).symm _ _)
end GlobalTheory.TorusExt
