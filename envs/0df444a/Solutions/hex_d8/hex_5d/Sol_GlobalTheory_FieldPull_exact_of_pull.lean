-- Prove2me | solution 1 for GlobalTheory.FieldPull.exact_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:18:44.869055+00:00
-- url     : https://prove2.me/submissions/cfc87de5-9db8-4835-8d1f-f4e22d4ca0f0

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_ArcPull_eq_pullQk_iff
import Theorems.hex_47.hex_1d.Thm_GlobalTheory_HomCalc_inv_rel
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_06.hex_8e.Thm_GlobalTheory_T_exists_degenerationValuesIso_fieldPullback
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {R K F : Type} [CommRing R] [IsDomain R] [Field K] [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing K) F] {φ : R →+* K}
namespace GlobalTheory.FieldPull
theorem _root_.solution (hG : GlobalFnsSt) {A : ArcF D R F} {A' : ArcF D K F} (hD : IsPullDeg φ A.D₀ A'.D₀)
    (hF : ArcPull.Compat φ F) (hx : ∀ (a : 𝓞 E) y, hD.xe (a • y) = a • hD.xe y) (hρ : A.ρ = A'.ρ) (hζ : A.I.ζ = A'.I.ζ)
    (hev : ∀ n a, A'.I.ev n a = pullQk hD hG hF A.bimult A'.bimult (A.I.ev n a)) :
    Exact (RingHom.id F) A A' ∧ Exact (RingHom.id F) A' A := by
  obtain ⟨I, he, hr⟩ := GlobalTheory.T.exists_degenerationValuesIso_fieldPullback hG R K φ _ _ hD F hF _ _ A.ν A'.ν
  have act : ∀ a y, I.e (A'.act a y) = A.act a (I.e y) := fun a y => A.ν.eX.injective (by
    rw [he, ArcF.act, ArcF.act, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, he, hx])
  have hq : ∀ n a, (A.q n a).1.1.toAdd = I.e (A'.q n a).1.1.toAdd ∧ I.Rel (A'.q n a).1.2 (A.q n a).1.2 := fun n a => by
    obtain ⟨a₁, a₂⟩ := (eq_pullQk_iff hD hG hF _ _ _ _).1 (hev n a)
    refine ⟨A.ν.eX.injective ?_, hr _ _ _ _ (A.hq n a).2 (A'.hq n a).2 a₂⟩
    rw [he, (A.hq n a).1, (A'.hq n a).1, a₁, AddEquiv.apply_symm_apply]
  refine ⟨⟨HomCalc.inv I, hρ, fun n _ => congrArg (fun z => ((z n : Fˣ) : F)) hζ, fun a y => ?_, fun n a _ =>
    ⟨I.e.eq_symm_apply.2 (hq n a).1.symm, HomCalc.inv_rel (hq n a).2⟩⟩,
    ⟨TateInh.homOfIso I, hρ.symm, fun n _ => congrArg (fun z => ((z n : Fˣ) : F)) hζ.symm, act, fun n a _ => hq n a⟩⟩
  refine I.e.symm_apply_eq.2 ?_
  rw [act]
  exact congrArg (A.act a) (I.e.apply_symm_apply y).symm
end GlobalTheory.FieldPull
