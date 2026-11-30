-- Prove2me | solution 1 for GlobalTheory.ArcModel.exists_lift_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:00.755577+00:00
-- url     : https://prove2.me/submissions/d2acca69-81c5-4e24-a48a-c10ca8ed3661

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_33.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharactersStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Theorems.hex_5d.hex_0a.Thm_P2M_GlobalTheory_ArcModel_ex_zero__ede0a03ced12
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcModel
open FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable [IsCommMonObj A] {O : Type} [CommRing O]
namespace GlobalTheory.ArcModel
theorem _root_.solution (r : Out.RingAct A O) (F : O →+* Module.End ℂ (Fin g → ℂ))
    (hF : ∀ x z, u.ex (F x z) = u.ex z ≫ r.act x) {X : Type} [AddCommGroup X] [Module O X] [Module.Projective O X]
    (c : X → (𝟙_ (Over (Sp ℂ)) ⟶ A)) (hadd : ∀ a b, c (a + b) = padd A (c a) (c b))
    (hlin : ∀ (a : O) y, c (a • y) = c y ≫ r.act a) :
    ∃ ct : X →+ (Fin g → ℂ), (∀ (a : O) x, ct (a • x) = F a (ct x)) ∧ ∀ x, u.ex (ct x) = c x := by
  letI : Module O (Fin g → ℂ) := Module.compHom _ F
  have c0 : c 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (mul_eq_left (a := c 0) (b := c 0)).1 this.symm
  let S : Submodule O (X × (Fin g → ℂ)) :=
    { carrier := {p | u.ex p.2 = c p.1}
      zero_mem' := (ex_zero' u).trans c0.symm
      add_mem' := fun {p q} hp hq => by
        change u.ex (p.2 + q.2) = c (p.1 + q.1)
        rw [u.ex_add, hadd, hp, hq]; rfl
      smul_mem' := fun a p hp => by
        change u.ex (F a p.2) = c (a • p.1)
        rw [hF, hlin, hp] }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ((LinearMap.fst O X _).comp S.subtype) LinearMap.id
    (fun x => by
      obtain ⟨z, hz⟩ := u.ex_onto (c x)
      exact ⟨⟨(x, z), hz⟩, rfl⟩)
  refine ⟨(((LinearMap.snd O X _).comp S.subtype).comp s).toAddMonoidHom, fun a x => ?_, fun x => ?_⟩
  · exact (((LinearMap.snd O X _).comp S.subtype).comp s).map_smul a x
  · exact (s x).2.trans (congrArg c (LinearMap.congr_fun hs x))
end GlobalTheory.ArcModel
