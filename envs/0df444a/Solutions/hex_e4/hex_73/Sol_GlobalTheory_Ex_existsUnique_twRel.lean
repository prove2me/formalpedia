-- Prove2me | solution 1 for GlobalTheory.Ex.existsUnique_twRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:31.478294+00:00
-- url     : https://prove2.me/submissions/88f89934-1c01-4842-8214-1ab0ed5aa6f9

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotWeilIsGrpPullback
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
attribute [instance] ArcF.mod
namespace GlobalTheory.Ex
theorem _root_.solution {O : Type} [CommRing O] {N : NumD O} {k : ℕ} (β : N.Form k) (u r : Oˣ) {j : ℕ} (h : r ^ j = u)
    (p : N.QT j) : ∃! p' : (N.twist β u).QT j, TwRel β u r p p' := by
  have hp : p.1.2 ^ j = N.io p.1.1.toAdd := p.2
  have h' := N.twG_pow β r p.1.2 (fun z => β.be p.1.1.toAdd z) (fun _ _ => map_add _ _ _) j
  let G : (N.twist β r).Gt := N.twG β r p.1.2 (fun z => β.be p.1.1.toAdd z) (fun _ _ => map_add _ _ _)
  let g : (N.twist β u).Gt := ⟨G.b, G.s, G.mult⟩
  have e : ∀ n : ℕ, (g ^ n).b = (G ^ n).b ∧ (g ^ n).s = (G ^ n).s := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine ⟨congrArg (· * G.b) ih.1, funext fun z => ?_⟩
      change (g ^ n).s z * G.s z / N.θ (N.c z) (g ^ n).b G.b = (G ^ n).s z * G.s z / N.θ (N.c z) (G ^ n).b G.b
      rw [ih.1, ih.2]
  refine ⟨⟨(p.1.1, g), ?_⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun q hq => Subtype.ext (Prod.ext hq.1
    (NumD.Gt.ext hq.2.1 (funext hq.2.2)))⟩
  refine NumD.Gt.ext ((e j).1.trans (h'.1.trans (by rw [hp]; rfl))) ((e j).2.trans (funext fun (z : N.X) =>
    (h'.2 z).trans ?_))
  rw [hp, mul_comm (β.be _ _), zpow_mul, zpow_natCast, h]
  exact (N.twist_τ β u _ z).symm
end GlobalTheory.Ex
