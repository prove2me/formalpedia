-- Prove2me | Theorems.hex_46.hex_4e.Thm_GlobalTheory_Ex_Trait_hasArcData_of_model
-- name    : GlobalTheory.Ex.Trait.hasArcData_of_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:16.905452+00:00
-- url     : https://prove2.me/theorems/464e0435-74a6-5ce3-836e-20a2ea6237e1
-- title:
--   Trait: has Arc Data of model
-- statement:
--   The Trait construction uses the has Arc Data of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AdmissibleBaseOfCompleteDvr.lean#L66-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AdmissibleBaseOfCompleteDvr.lean#L66-L176

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_fc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamilyFibreEqUniformisedPullbackGenericFibreStatement
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissibleStatement
import Definitions.hex_71.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRExtensionTorsionRationalStatement
import Definitions.hex_fe.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsionStatement
import Definitions.hex_bf.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsomorphismValuesCocycleEqBundleIsoValueStatement
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoCommActionAbelianPartTorsionStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianPullbackLineBundleStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelIsoOfValuedAgreementOverFieldStatement
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsMatchOfLevelGeFourStatement
import Definitions.hex_fa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLeStatement
import Definitions.hex_f1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionValuedFieldTwistedUniformisationStatement
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionOfOneAlgClosedFieldStatement
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_46.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
set_option maxHeartbeats 1000000

theorem GlobalTheory.Ex.Trait.hasArcData_of_model (hV : HV) (h6 : Laws6) (hU : GlobalTheory.LN.UDvrSt) (hH : GlobalTheory.LN.HomExtSt) (hT : ThetaPtDeterminesSt)
    (hE : EndDeterminedOnTorsionSt) (hTU : ThetaUnifAV) {W₀ : ValuationSubring ℂ} (Y : Model Xo c (c.V W₀).subtype)
    {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'} {ϖ : O'}
    (a : ArcIn D l (c.V W₀).subtype O' b) (hB : GlobalTheory.LN.ArcBase O' ϖ) {C : Type} [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing O') C] (A : Lift a C)
    {u : Cˣ} {r : ℕ → Cˣ} {o : Full D C} (M : Mdl o) (f : O' →+* M.W) (u₀ : M.W) (hI : A.ν.IntN)
    (hR : Realises o A.arc A.be u r) (hu₁ : ‖(u : C)‖ < 1)
    (hu : (u : C) = algebraMap (FractionRing M.W) C (algebraMap _ _ u₀)) (hf : Along f C) {χ : Sp M.W ⟶ Y.X}
    (m : SABMap M.t Y.t χ) {y : Sp (FractionRing M.W) ⟶ Xo.XF c} (hy : y ≫ Y.j = jK M.W ≫ χ)
    {φ₀ : o.P.A.left ⟶ Y.oF.t.G.left}
    (hφ : M.φ ≫ M.P.U.gen.inv.left ≫ pullback.fst M.t.G.hom (jK M.W) ≫ m.φ = φ₀ ≫ Y.m.φ)
    (hA : ∀ v, (o.I.ev l.A v).left ≫ φ₀ = (jFK (R := M.W) C ≫ y) ≫ (Y.oF.etaA v).left)
    (hM : ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
      (o.I.ev l.M v).left ≫ φ₀ = (jFK (R := M.W) C ≫ y) ≫ (Y.oF.eta v).left)
    (t₁ : RatTors M.P.D.toPre.P C 3)
    (t₂ : ∀ (B : PolAV (Sp M.W)) ψ, IsGrpPullback B.A a.D₀.P.A (spMap f) ψ → RatTors B C 3) :
    Y.HasArcData a (IsLocalRing.maximalIdeal M.W) f u₀ χ := by sorry
