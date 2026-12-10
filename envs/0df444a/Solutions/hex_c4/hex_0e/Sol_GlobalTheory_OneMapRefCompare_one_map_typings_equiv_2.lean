-- Prove2me | solution 2 for GlobalTheory.OneMapRefCompare.one_map_typings_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:07.598871+00:00
-- url     : https://prove2.me/submissions/71131ea8-81f6-4077-b04a-7706c5271fe6

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_1d.hex_0a.Thm_GlobalTheory_OneMapRefCompare_cover_const
import Theorems.hex_33.hex_cf.Thm_GlobalTheory_OneMapRefCompare_equivAt_iff
import Theorems.hex_65.hex_a6.Thm_GlobalTheory_OneMapRefCompare_identity_iff
import Theorems.hex_5b.hex_f2.Thm_GlobalTheory_OneMapRefCompare_phRat_of_rationalLaw
import Theorems.hex_56.hex_40.Thm_GlobalTheory_OneMapRefCompare_row_iff
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_OneMapRefCompare_secondPins_of_pins
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_OneMapRefCompare_pins_of_secondPins
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_OneMapRefCompare_secondAt_firstOf
import Theorems.hex_61.hex_61.Thm_GlobalTheory_OneMapRefCompare_secondRowField_of
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_OneMapRefCompare_firstRow_iff
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_15.hex_62.Thm_GlobalTheory_PhaseRationalDegenerate_IsRat_act
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution :
    (R.Char F → FWTie T R κ v₀ →
      (∀ O : OMDat T.toCore R i Unit fun _ => A.μ0,
        O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) →
        (∃ h, Reads O (v₀ i (sg0 D A)) h ∧ SecondPins O (κ i) (v₀ i (sg0 D A)) h) ∧
        (∀ cc, O.EquivAt (κ i) cc ↔ LevelLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n O.lev2 cc) ∧
        (∃ u : O.c'.F, (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ (O.dδ ()).cδ = (O.dδ ()).eF u • 1 ∧
          ∀ h, Reads O (v₀ i (sg0 D A)) h → ∀ cc ph, GlobalTheory.PhaseRational.IdentityAt O (κ i) cc ph ↔
            (∀ k, ‖cc k‖ = 1) ∧ ‖ph‖ = 1 ∧ ∃ z ∈ Subgroup.center G, ∃ ze ∈ D.what₂.embLL.toRatAlgHom.fieldRange,
              (∃ m : ℕ, 0 < m ∧ ze ^ m = 1) ∧ ClassSum O (κ i) (v₀ i (sg0 D A)) cc h (κ i).n ((ze * u)⁻¹ * ph) z) ∧
        (∀ cc ph, O.EquivAt (κ i) cc → RationalLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) cc ph →
          O.PhRat (κ i) (v₀ i (sg0 D A)) cc ph) ∧
        (O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange → ∀ h, Reads O (v₀ i (sg0 D A)) h →
          ((∃ cc ph, O.OneMapOf (κ i) (v₀ i (sg0 D A)) cc ph) ↔ SecondAt O (κ i) (v₀ i (sg0 D A)) h))) ∧
      ∀ (c' : Coeff T.Q.l) (hle : T.Q.c.F ≤ c'.F) (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i) jL lev c0' io dδ
        (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)) La Nc gam vol ep w,
        LiftPins T R i (wtA (κ i)) (v₀ i (sg0 D A)) lev c0' io jL → CoverPins T R i dδ →
        ClassPins T R i c0' dδ h La Nc gam vol ep w →
        ∃ X : Extra (Cl := Cl) dδ,
          Reads (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (v₀ i (sg0 D A)) h ∧
          (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X).Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i)
            (T.x₀ ((i : ℕ) + 1) (sigB T hle)) ∧
          (SecondAt (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (κ i) (v₀ i (sg0 D A)) h ↔
            OneMapAt T R i hle hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) lev c0' io dδ h La Nc gam vol ep w)) ∧
    (FirstRow T R F κ v₀ i ↔ SecondRowField T R F κ v₀ i) ∧
    (OneMapRef T R F κ v₀ i → FirstRow T R F κ v₀ i) := by
  refine ⟨fun hC fw => ⟨fun O hP => ?_, fun c' hle hV jL lev c0' io dδ Cl _ h La Nc gam vol ep w h1 h2 h3 => ?_⟩,
    firstRow_iff T R F κ v₀ i, fun H => (firstRow_iff T R F κ v₀ i).2 (secondRowField_of T R F κ v₀ i H)⟩
  · have hn := (fw.kap i (D.eTau.symm 1)).2.2
    obtain ⟨u, ⟨m, hm, hu⟩, hd⟩ := cover_const O (κ i) _ fw.laws hC.lev hP
    exact ⟨secondPins_of_pins O _ _ hP, fun cc => equivAt_iff O _ cc fw.laws.toLawsM hP.act.1,
      ⟨u, ⟨m, hm, hu⟩, hd, fun h hR cc => identity_iff O _ _ cc h fw.laws.toLawsM hP.act.2 hC.thP.thF_mem
        (hn.trans (D.sp.V_rank _ (Nat.le_add_left _ _) i.2).symm) hR.1 hR.2
        (fun e => by rw [e, zero_pow hm.ne'] at hu; exact zero_ne_one hu) hd⟩,
      fun cc _ hE => phRat_of_rationalLaw O _ _ cc hE hC.grp.chiW hC.thP.thG,
      fun hF h hR => row_iff O _ _ h fw.laws hC hn hF hP hR⟩
  · obtain ⟨X, hR, hP⟩ := pins_of_secondPins hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws hC h1 h2 h3
    exact ⟨X, hR, hP, secondAt_firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws.pins.2.1.2 h2.2.2 X⟩
end GlobalTheory.OneMapRefCompare
