-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.nonempty_algRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:11.120326+00:00
-- url     : https://prove2.me/submissions/f87211ef-3f78-4cb7-bf0e-c238b81fa74d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_79.hex_e8.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartB
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Definitions.hex_d4.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionTransitionPolynomial
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_6f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionLocalChartPolynomial
import Definitions.hex_db.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRing
import Definitions.hex_4f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalization
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Theorems.hex_40.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_exists_params_of_regular
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_isRegularLocalRing_chart
import Theorems.hex_0f.hex_f1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_not_mem_conePts_top__4326da7cf6b2
import Theorems.hex_31.hex_b1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_isUnit_algebraMap_locRing__cc8340aad698
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_ChartInv_chart_coord_ratio
import Theorems.hex_ac.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_ChartInv_isOpen_alt_bis
import Theorems.hex_b9.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_isRegularLocalRing_chart
import Theorems.hex_e5.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_compact_open_embedding
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_isOpen_alt_bis
import Theorems.hex_0a.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_chart_image_and_trans
import Theorems.hex_0c.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_chart_lifts_package
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_AnForm_R_eval_bind_one
import Theorems.hex_9f.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_pC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct KaehlerDifferential
open GlobalTheory.CompanionTheory.Ar.Cmp.SncRes
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (e : ℕ) (hP : IsArithVar (mCoordIdeal y) (e + 1))
    (hsm : SmoothGenericFibreM y) :
    Nonempty (ReciprocityTheory.AnForm.R.AlgRes ι (pC (mCoordIdeal y)) ⊤ e) := by
  classical
  have hPh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal y)) := isMultiHomogIdeal_pC hP.2.1.2.1
  obtain ⟨hcpt, hsrc⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.compact_open_embedding K ι _ hPh
  obtain ⟨himage, htrans⟩ := chart_image_and_trans K ι _ hPh
  obtain ⟨hcover, hliftmem, hcompat, hsurj, hinj, -⟩ := chart_lifts_package K ι _ _ hPh hPh
  have hinv := ChartInv.chart_coord_ratio K ι _ hPh
  have hreg := isRegularLocalRing_chart K ι Ω y e hP hsm
  have hdata : ∀ (p : (k : K) → ι k) (x) (hx : x ∈ src (pC (mCoordIdeal y)) p), _ :=
    fun p x hx => exists_params_of_regular (ideal (pC (mCoordIdeal y)) p) (coord (pC (mCoordIdeal y)) p x)
      (by
        have h : coord (pC (mCoordIdeal y)) p x ∈ coord (pC (mCoordIdeal y)) p '' src (pC (mCoordIdeal y)) p :=
          ⟨x, hx, rfl⟩
        rw [himage p] at h
        exact h) e (hreg p x hx).1 (hreg p x hx).2
  let E := Fintype.equivFin ((k : K) → ι k)
  exact ⟨
    { M := Pts (pC (mCoordIdeal y))
      compact := hcpt
      n := Fintype.card ((k : K) → ι k)
      amb := fun _ => Fintype.card (Σ k, ι k)
      ideal := fun i => ideal _ (E.symm i)
      src := fun i => src _ (E.symm i)
      isOpen_alt_bis := fun i => (hsrc _).1
      cover := fun x => by
        obtain ⟨p, hp⟩ := hcover x
        obtain ⟨i, rfl⟩ := E.symm.surjective p
        exact ⟨i, hp⟩
      coord := fun i => coord _ (E.symm i)
      isEmbedding := fun i => (hsrc _).2
      image := fun i => himage _
      trans := fun i j => htrans _ _
      regular := fun i x hx => (hreg _ x hx).1
      dim := fun i x hx => (hreg _ x hx).2
      lift := fun i => GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.lift (E.symm i)
      lift_one := fun i => ⟨E.symm i, fun k => by simp [GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.lift]⟩
      lift_mem := fun i => hliftmem _
      compat := fun i j => hcompat _ _
      surj := fun z hz _ => by
        obtain ⟨p, x, hx, h⟩ := hsurj z hz
        obtain ⟨i, rfl⟩ := E.symm.surjective p
        exact ⟨i, x, hx, h⟩
      inj := fun i j x hx x' hx' _ h => hinj _ _ x hx x' hx' h
      inv := fun i x hx _ p' hp' => hinv _ x hx p' hp'
      bd := fun _ => ⊤
      le_bd := fun _ => le_top
      zero_bd := fun i x hx =>
        ⟨fun h => absurd (h 1 Submodule.mem_top) (by simp), fun h => absurd h (not_mem_conePts_top' _)⟩
      rc := 0
      comp := Fin.elim0
      sncAt := fun i x hx =>
        { r := (hdata _ x hx).choose
          J := ∅
          h := 1
          σ := fun _ => none
          σ_injOn := by simp
          σ_eq_none := by simp
          span_eq := (hdata _ x hx).choose_spec
          eval_h := by simp
          mem_bd := Submodule.mem_top
          le_span := fun g _ => by simp }
      comp_eq := fun i x hx => ⟨src _ (E.symm i), (hsrc _).1, hx, subset_rfl, fun k => k.elim0⟩
      mult := fun f a hf hfP hz => ⟨Fin.elim0, fun i x hx =>
        ⟨_, isUnit_algebraMap_locRing' _ _ _ (by
          rw [ReciprocityTheory.AnForm.R.eval_bind_one]
          intro h0
          exact not_mem_conePts_top' _ (hz _ (hliftmem _ x hx) h0)), by simp⟩⟩ }⟩
end GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
