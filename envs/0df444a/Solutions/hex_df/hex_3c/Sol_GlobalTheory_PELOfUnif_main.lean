-- Prove2me | solution 1 for GlobalTheory.PELOfUnif.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:12:54.129618+00:00
-- url     : https://prove2.me/submissions/5760a407-b805-4d44-836d-25fe38ac432e

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_b2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionDegenerationLinearUniformisationStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTriple
import Definitions.hex_2a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundleStatement
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTripleLinearTorsionIso
import Theorems.hex_3b.hex_b5.Thm_GlobalTheory_PELOfUnif_exists_oAct_unif
import Theorems.hex_7d.hex_f9.Thm_GlobalTheory_PELOfUnif_w0_mul_bar_w0_eq_d_add_one_div_four
import Theorems.hex_4e.hex_4c.Thm_GlobalTheory_T_exists_ring_action_degeneration_linear_uniformisation
import Theorems.hex_47.hex_c4.Thm_GlobalTheory_T_psiFunction_eq_theta_of_primitive_lineBundle
import Theorems.hex_e6.hex_e4.Thm_GlobalTheory_UT_torsionIso_of_pelUnif
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.PELOfUnif
namespace GlobalTheory.PELOfUnif
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R), AdmBase R I → ∀ (t : SAB H (Sp R)) (D : DegData R I) (A : PolAV (Sp (FractionRing R))) (U : Unif I D A t.G), U.LG = t.PP → ∃ P : PELUnif I t, P.D = D ∧ P.A = A ∧ HEq P.U U ∧ P.TorsionIso := by
  intro hL h₁ h₂ h₃ h₄ E _ _ _ H R _ _ _ I hR t D A U hU
  letI := H.starRing
  have adj : ∀ a, LBIso (cubeLB t.G ![fst t.G t.G ≫ t.act.toRingAct.act a, snd t.G t.G] U.LG.L)
      (cubeLB t.G ![fst t.G t.G, snd t.G t.G ≫ t.act.toRingAct.act (star a)] U.LG.L) := by
    rw [hU]; exact t.adj
  have prim : LBIso U.LG.L (cubeLB t.G ![𝟙 t.G, t.act.toRingAct.act H.w0] U.LG.L) := by
    rw [hU]; exact t.prim
  obtain ⟨oA, hA⟩ := exists_oAct_unif U.toUnifPre t.act.toRingAct adj
  obtain ⟨md, oD, lin⟩ := GlobalTheory.T.exists_ring_action_degeneration_linear_uniformisation hL h₁ h₂ h₃ h₄ R I hR D A t.G t.semi U _ oA t.act.toRingAct hA adj
  have hd := H.d_mod
  have w0 := GlobalTheory.T.psiFunction_eq_theta_of_primitive_lineBundle hL h₁ h₂ h₃ h₄ R I hR D A t.G t.semi U _ oD oA t.act.toRingAct lin adj H.w0 ((H.d + 1) / 4)
    (by show H.w0 + H.bar H.w0 = 1; rw [GlobalTheory.HostModel.cmHost_bar_halfIntegerGenerator, add_sub_cancel]) (w0_mul_bar_w0_eq_d_add_one_div_four H) (by omega)
    (Nat.even_iff.2 (by omega)) prim
  let P : PELUnif I t := { D := D, mod := md, oD := oD, A := A, oA := oA, U := U, bundle := hU, lin := lin, w0 := w0 }
  exact ⟨P, rfl, rfl, HEq.rfl, GlobalTheory.UT.torsionIso_of_pelUnif hL h₁ h₂ h₃ h₄ E H R I hR t P⟩
end GlobalTheory.PELOfUnif
