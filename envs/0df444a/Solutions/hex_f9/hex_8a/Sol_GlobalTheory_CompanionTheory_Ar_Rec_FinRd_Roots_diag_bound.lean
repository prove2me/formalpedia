-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.diag_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:03:19.272221+00:00
-- url     : https://prove2.me/submissions/7cea15cf-b686-4e21-b7bd-8ac086a98f0b

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_df.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrCoordRatioValueStatement
import Definitions.hex_b8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializationCoordRatioValueStatement
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_16.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBoundStatement
import Definitions.hex_78.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBoundStatement
import Definitions.hex_49.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameRelayBoundStatement
import Definitions.hex_59.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrLieModelLatticeStatement
import Definitions.hex_7c.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatioStatement
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Definitions.hex_92.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompleteDvrBoundStatement
import Definitions.hex_94.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameArchimedeanStatement
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_b6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameCombinedStatement
import Definitions.hex_a1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameTotalBoundStatement
import Definitions.hex_c7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameHeightEstimateStatement
import Definitions.hex_9f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameDegreeBound
import Theorems.hex_0d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_compare
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_compare
import Theorems.hex_c9.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ram_pos
import Theorems.hex_8e.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_complete_dvr_lie_model_lattice
import Theorems.hex_01.hex_86.Thm_GlobalTheory_CompanionTheory_Relay_root_origin_frame_relay_bound
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_41.Thm_GlobalTheory_T_complete_dvr_lie_model_lattice
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_T_finite_residue_absolute_value
import Theorems.hex_45.hex_3d.Thm_GlobalTheory_T_flag_equal_change_lower_triangular
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_T_root_origin_complete_dvr_bound
import Theorems.hex_64.hex_13.Thm_GlobalTheory_T_root_origin_frame_archimedean
import Theorems.hex_56.hex_39.Thm_GlobalTheory_T_root_origin_frame_local_bound
import Theorems.hex_6b.hex_cd.Thm_GlobalTheory_T_root_origin_frame_relay_bound
import Theorems.hex_f2.hex_75.Thm_GlobalTheory_T_triangular_span_coeff_ratio
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_TransferCompare_compare
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (SS : Finset ℕ) (RM : Top.RootModel (CMType H) (Dw.p + Dw.q)) (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys) (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (A : Subring RM.Ω) (p : ℕ) [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p) (ev : A →+* PadicAlgCl p), z ∈ Small.algPts p (mCoordIdeal RM.y) → (∀ x : A, Small.HasVal RM.y 0 (x : RM.Ω) z (ev x)) → FinRd.GoodRing Fr A → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io) (evT : A →+* T.Fr) (zT : letI := io.toAlgebra; FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), FinRd.IsIntPt Fr A ev la T io e y evT zT t → ∀ (zV : Spec (CommRingCat.of T.V) ⟶ Or.𝔐.X), FinRd.Roots.ReadsPt Or.𝔐.ξ A T evT zV → Or.𝔐.OmVB → 0 < Dw.p + Dw.q →
    (∀ p' : ℕ, p'.Prime → (p' : ℤ) ∣ discr E → p' ∈ SS) →
    ∀ (s : CMType H ⊕ CMType H) (b : Fin (labelRk Dw s) → Or.𝔐.Li)
      (Tm : Matrix (Fin (labelRk Dw s)) (Fin (labelRk Dw s)) RM.Ω) (hT : ∀ i j, Tm i j ∈ A),
      (∀ i : ℕ, flagStep RM.Ω b i = flagStep RM.Ω (Or.Fl.b s) i) →
      (Or.𝔐.V s).IsFrameAt b ⟨centre zV, Or.𝔐.all _⟩ → (∀ i, b i = ∑ j, Tm i j • Or.Fl.b s j) →
      (∀ i, evT ⟨Tm i i, hT i i⟩ ≠ 0) → ∀ i,
      |Real.log (absT p la T e (evT ⟨Tm i i, hT i i⟩)) - Real.log (absT p la T e (t (Small.labelIx Dw ⟨s, i⟩) : T.Fr))| ≤
        Small.latExp E SS p * Real.log p := by
  intro hG E _ _ _ _ H Dw l Xo c O _ β Y SS RM Sys Fx Or Fr A p _ z ev hz hval hA la T io e y evT zT t hI zV hR hOm hpq
    hSS s b Tm hT hfl hfr hb hd i
  have hpla : (p : 𝓞 c.F) ∈ la.asIdeal := hI.1
  have he : 0 < e := hI.2.1.1
  obtain ⟨hmul, hone, hpos, hle⟩ := GlobalTheory.T.finite_residue_absolute_value E H l c p la T e he (ram_pos hpla)
  obtain ⟨EC, _, _, MC, ρC, hact⟩ := GlobalTheory.T.root_origin_complete_dvr_bound E H Dw l Xo c O β Y SS RM Sys Fx Or T zV
  letI : Module T.V EC := Module.compHom EC (algebraMap T.V T.Fr)
  haveI : IsScalarTower T.V T.Fr EC := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨σ, hσ, -⟩ := GlobalTheory.T.root_origin_frame_archimedean E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT zT t hI
    zV hR s
  choose u hu huv using GlobalTheory.T.root_origin_frame_local_bound E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT zT t hI
    zV hR EC MC s
  obtain ⟨hli, yb, htri, hspan⟩ := GlobalTheory.T.root_origin_frame_relay_bound hG E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y
    evT zT t hI zV hR EC MC ρC hact s u σ hu hσ
  haveI := Or.𝔐.t.semi.smooth
  have hW := GlobalTheory.T.complete_dvr_lie_model_lattice Or.𝔐.X Or.𝔐.t.G RM.Ω Or.𝔐.ξ Or.𝔐.Li Or.𝔐.M T zV EC MC A evT Or.𝔐.tie.gen inferInstance
    (Or.𝔐.all _) (Or.𝔐.all _) hR (Or.𝔐.V s) _ b (Or.Fl.b s) Tm u hT hfr hb huv
  obtain ⟨d, d', hd1, hd2, hμ, hμ'⟩ := compare hG E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y
    evT zT t hI zV hR hOm hpq hSS EC MC ρC hact s σ hσ
  have hlow := (GlobalTheory.T.flag_equal_change_lower_triangular RM.Ω Or.𝔐.Li _ b (Or.Fl.b s) Tm hfr.1 hfl hb).2
  have htri2 : TriIn u (fun i => evT ⟨Tm i i, hT i i⟩) (fun i => ∑ j, evT ⟨Tm i j, hT i j⟩ • u j) := fun i =>
    ⟨fun j => evT ⟨Tm i j, hT i j⟩, rfl, fun j hij => by
      have : (⟨Tm i j, hT i j⟩ : A) = 0 := Subtype.ext (hlow i j hij)
      show evT ⟨Tm i j, hT i j⟩ = 0
      rw [this, map_zero], rfl⟩
  have c1 := GlobalTheory.T.triangular_span_coeff_ratio T.V T.Fr EC _ u yb _ _ _ d hli htri htri2 hd
    (fun x hx => by
      rw [← hW]
      exact hd1 x (hspan ▸ hx)) i
  have c2 := GlobalTheory.T.triangular_span_coeff_ratio T.V T.Fr EC _ u _ yb _ _ d' hli htri2 htri (fun j => Units.ne_zero _)
    (fun x hx => by
      rw [← hspan]
      exact hd2 x (hW ▸ hx)) i
  obtain ⟨g1, hg1⟩ := c1
  obtain ⟨g2, hg2⟩ := c2
  set a := evT ⟨Tm i i, hT i i⟩ with ha
  set τ : T.Fr := (t (Small.labelIx Dw ⟨s, i⟩) : T.Fr) with hτ
  replace hg1 : algebraMap T.V T.Fr d * τ = algebraMap T.V T.Fr g1 * a := hg1
  replace hg2 : algebraMap T.V T.Fr d' * a = algebraMap T.V T.Fr g2 * τ := hg2
  have hx : 0 < absT p la T e a := hpos _ (hd i)
  have hy : 0 < absT p la T e τ := hpos _ (Units.ne_zero _)
  have hg1' : absT p la T e (algebraMap T.V T.Fr g1) ≤ 1 := (hle _).2 ⟨g1, rfl⟩
  have hg2' : absT p la T e (algebraMap T.V T.Fr g2) ≤ 1 := (hle _).2 ⟨g2, rfl⟩
  have e1 := congrArg (absT p la T e) hg1
  have e2 := congrArg (absT p la T e) hg2
  rw [hmul, hmul] at e1 e2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set P := (p : ℝ) ^ (-Small.latExp E SS p) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hp0 _
  have hlogP : Real.log P = -(Small.latExp E SS p * Real.log p) := by
    rw [hP, Real.log_rpow hp0]
    ring
  have b1 : P * absT p la T e τ ≤ absT p la T e a := by
    calc P * absT p la T e τ ≤ absT p la T e (algebraMap T.V T.Fr d) * absT p la T e τ :=
          mul_le_mul_of_nonneg_right hμ hy.le
      _ = absT p la T e (algebraMap T.V T.Fr g1) * absT p la T e a := e1
      _ ≤ 1 * absT p la T e a := mul_le_mul_of_nonneg_right hg1' hx.le
      _ = _ := one_mul _
  have b2 : P * absT p la T e a ≤ absT p la T e τ := by
    calc P * absT p la T e a ≤ absT p la T e (algebraMap T.V T.Fr d') * absT p la T e a :=
          mul_le_mul_of_nonneg_right hμ' hx.le
      _ = absT p la T e (algebraMap T.V T.Fr g2) * absT p la T e τ := e2
      _ ≤ 1 * absT p la T e τ := mul_le_mul_of_nonneg_right hg2' hy.le
      _ = _ := one_mul _
  have l1 := Real.log_le_log (mul_pos hP0 hy) b1
  have l2 := Real.log_le_log (mul_pos hP0 hx) b2
  rw [Real.log_mul hP0.ne' hy.ne', hlogP] at l1
  rw [Real.log_mul hP0.ne' hx.ne', hlogP] at l2
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
