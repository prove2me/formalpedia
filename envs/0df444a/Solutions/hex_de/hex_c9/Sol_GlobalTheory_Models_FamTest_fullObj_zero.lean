-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.fullObj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:19:12.42229+00:00
-- url     : https://prove2.me/submissions/be8fb853-c21e-4588-b4a8-4ea5ccb70490

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_Models_FamTest_exists_roots
import Theorems.hex_26.hex_f9.Thm_GlobalTheory_Models_FamTest_weilIs_zero
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Models_Inhab_isProper_zeroTriple
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.Models.FamTest
theorem _root_.solution {n N : ℕ} {S : Scheme.{0}} (s : S ⟶ Sp (RZ H n N)) :
    FullObj (Test.zeroDatum H) s (Inhab.zeroTriple H S) (fun _ => 1) := by
  refine ⟨Inhab.isProper_zeroTriple S, (Out.Inh.zeroPolAV S).ample, (Out.Inh.zeroPolAV S).ktriv,
    fun _ _ => (_root_.mul_one _).symm, fun _ => rfl, fun k _ _ _ x β _ => ⟨fun τ => ?_, ?_⟩⟩
  · have h : LieMult (Inhab.zeroTriple H S).act x τ 0 :=
      ⟨Fin.elim0, fun i => i.elim0, fun w _ => ⟨Fin.elim0, ⟨Fin.elim0, fun i => i.elim0, toUnit_unique _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩⟩
    exact ⟨fun _ => h, fun _ => h⟩
  · obtain ⟨ζ, h₁, h₂, h₃⟩ := exists_roots β
    refine ⟨⟨ζ, h₁, h₂, fun _ _ => 1, fun _ _ _ => toUnit_unique _ _, fun _ _ _ => toUnit_unique _ _,
      fun _ _ a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩, fun _ _ _ => ⟨fun _ => ⟨PUnit.unit, toUnit_unique _ _⟩,
        fun _ => toUnit_unique _ _⟩, fun _ _ _ _ _ => toUnit_unique _ _, fun m _ a b => ?_⟩, h₃,
      fun _ => toUnit_unique _ _⟩
    have e : unitOn (ζ m ^ (Test.zeroDatum H).EF a b) = 1 := by
      show unitOn (ζ m ^ (0 : ℤ)) = 1
      rw [zpow_zero]; exact map_one _
    exact e ▸ weilIs_zero (Over.mk x) m
end GlobalTheory.Models.FamTest
