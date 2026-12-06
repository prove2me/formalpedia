-- Prove2me | solution 1 for GlobalTheory.UnboxQk.exists_unbox
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:26:28.809854+00:00
-- url     : https://prove2.me/submissions/ccb9ec7f-3117-44c6-8026-4eaa8fb95ea7

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpBijFOfAdmissibleBase
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsBoxQkToA
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_BoxQk_exists_boxGt
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_BoxQk_pt_ext
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_bc.hex_13.Thm_GlobalTheory_UnboxQk_exists_comp
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_UnboxQk_position_val
import Theorems.hex_c0.hex_cb.Thm_GlobalTheory_UnboxQk_sum_position
import Theorems.hex_0f.hex_72.Thm_GlobalTheory_UnboxQk_unbox_isAdd
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_UnboxQk_unbox_isIota
import Theorems.hex_91.hex_d9.Thm_GlobalTheory_UnboxQk_unbox_isZero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem exists_unboxGt (hG : GlobalFnsSt) (g' : GtPtF D' F) : ∃ g : Fin j → GtPtF D F, IsBoxGtF pD F g' g := by
  obtain ⟨y, J, hJ⟩ := exists_good_chart D F
  obtain ⟨J', hJ'⟩ := exists_good_at D'.P.isLB y
  choose g hb hv using exists_comp pD hJ hJ' hG g'
  obtain ⟨g'', h⟩ := exists_boxGt pD hG g
  have eb : g''.b = g'.b := pt_ext pD fun i => (h.1 i).trans (hb i)
  have add : ∀ a b, charVal g'' a y J' = charVal g' a y J' → charVal g'' b y J' = charVal g' b y J' →
      charVal g'' (a + b) y J' = charVal g' (a + b) y J' := fun a b ha hb => by
    have e₁ := charVal_add g'' hJ' a b
    rw [eb, ha, hb, ← charVal_add g' hJ' a b] at e₁
    exact mul_right_cancel e₁
  have all : ∀ x, charVal g'' x y J' = charVal g' x y J' := fun x => by
    rw [← sum_position pD x]
    refine Finset.sum_induction _ (fun x => charVal g'' x y J' = charVal g' x y J') add
      ((charVal_zero g'' hJ').trans (charVal_zero g' hJ').symm) fun i _ => ?_
    have e := (position_val pD hJ hJ' h i (pD.xe x i)).trans (hv i _)
    rw [eb] at e
    exact mul_left_cancel e
  obtain rfl : g'' = g' := gt_ext_val_at eb hJ' all
  exact ⟨g, h⟩
end Deg
end GlobalTheory.UnboxQk
end
end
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem solution (hG : GlobalFnsSt) (hB : D.TauBimult) {k : ℕ} (p' : QkPt D' F k) :
    ∃ p : Fin j → QkPt D F k, IsBoxQk pD F k p' p := by
  choose ub hub using fun g' : GtPtF D' F => exists_unboxGt pD hG g'
  obtain ⟨h, ⟨gs, g₀, gst, gl⟩, hι⟩ := p'.eq
  exact ⟨fun i => ⟨pD.xe p'.y i, ub p'.g i, ub h i,
    ⟨fun n => ub (gs n) i, unbox_isZero pD (hub _) g₀ i,
      fun n => unbox_isAdd pD hG (hub _) (hub _) (hub _) (gst n) i, congrArg (fun g => ub g i) gl⟩,
    unbox_isIota pD hB (hub _) hι i⟩, rfl, hub _⟩
