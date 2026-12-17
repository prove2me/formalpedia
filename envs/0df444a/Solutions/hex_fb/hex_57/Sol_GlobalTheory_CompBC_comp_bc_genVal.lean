-- Prove2me | solution 1 for GlobalTheory.CompBC.comp_bc_genVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:51:35.182729+00:00
-- url     : https://prove2.me/submissions/fbba56ed-2bd8-4e5a-a448-f00a004534b7

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegre
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldBaseChangePullbackStatement
import Definitions.hex_42.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValues
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_CompBC_ptF_res
import Theorems.hex_ef.hex_c2.Thm_GlobalTheory_CompBC_ptF_frMap
import Theorems.hex_23.hex_8c.Thm_GlobalTheory_CompBC_finite_incF
import Theorems.hex_ea.hex_3b.Thm_GlobalTheory_CompBC_comp_equiv
import Theorems.hex_f8.hex_05.Thm_Formalism_L2_Pj_FrPt_res_ext
import Theorems.hex_3e.hex_ae.Thm_Formalism_L2_Pj_evR_frMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_e9.hex_c2.Thm_GlobalTheory_AllWt_liesOn_genFr
import Theorems.hex_f0.hex_1f.Thm_GlobalTheory_AllWt_secZ_nat
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_20.hex_d6.Thm_GlobalTheory_CompHt_genVal_apply
import Theorems.hex_9f.hex_c1.Thm_GlobalTheory_CompHt_genVal_eq_zero_iff
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_4e.hex_55.Thm_GlobalTheory_FieldBC_rulBC_sec_val_linear
import Theorems.hex_52.hex_42.Thm_GlobalTheory_FlagTan_evR_frMap
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_HolPeriods_Uniformises_comp_equiv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_d9.hex_63.Thm_GlobalTheory_IsQuasiRegularSeq_comp_equiv
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_21.hex_4c.Thm_GlobalTheory_PointUnif_IsExp_comp_equiv
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_fb.hex_01.Thm_GlobalTheory_UnifComp_ptF_frMap
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_92.Thm_GlobalTheory_isoTransvection_injective
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompBC
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CompBC
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c c' : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (hle : c.F ≤ c'.F), FnAlgClosed Xo c → ∃ eC : Comp Xo c ≃ Comp Xo c', ∀ (Z : Comp Xo c) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, (GlobalTheory.CompHt.genVal (eC Z) (GlobalTheory.FieldBC.rulBC hle f) = 0 ↔ GlobalTheory.CompHt.genVal Z f = 0) := by
  intro E _ _ _ H Dw l Xo c c' hle hac
  obtain ⟨eC, heC⟩ := comp_equiv hle hac
  refine ⟨eC, fun Z a n f hf => ?_⟩
  have hf' : f ∈ secZ Xo c (fun i => (ex Dw a n i : ℤ)) := by rw [secZ_nat]; exact hf
  have hBC := (GlobalTheory.FieldBC.rulBC_sec_val_linear E H Dw l Xo c c' hle).1 a n f hf
  have hg' : GlobalTheory.FieldBC.rulBC hle f ∈ secZ Xo c' (fun i => (ex Dw a n i : ℤ)) := by rw [secZ_nat]; exact hBC.1
  rw [genVal_eq_zero_iff E H Dw l Xo c' (eC Z) _ _ hg']
  constructor
  · intro h0
    have hG : GenFrEx Xo c := (Reg.genFrEx_and_genFromTest E H Dw l Xo c).1
    rw [genVal_apply hG]
    let y := genFr hG Z
    let L := AlgebraicClosure (Om Z)
    letI : Algebra c.F c'.F := (incF c c' hle).toAlgebra
    haveI : Module.Finite c.F c'.F := finite_incF hle
    let j : c'.F →ₐ[c.F] L := IsAlgClosed.lift
    letI : Algebra c'.F L := j.toRingHom.toAlgebra
    have hAO : AlgOver c c' hle L := fun a => j.commutes a
    let φ : Om Z →ₐ[c.F] L := IsScalarTower.toAlgHom c.F (Om Z) L
    obtain ⟨z, hz⟩ := GlobalTheory.FlagTan.exists_frMap φ y
    have h1 := h0 L (z.ext hle hAO) (fun s => by
      show ptF (z.ext hle hAO) s ∈ ((eC Z : Comp Xo c') : Set (Xo.XF c'))
      rw [heC Z]
      show (ptF (z.ext hle hAO) ≫ pF Xo hle) s ∈ (Z : Set (Xo.XF c))
      rw [ptF_res hle hAO, FrPt.res_ext, ptF_frMap hz]
      exact liesOn_genFr hG Z _)
    rw [hBC.2 L hAO, FrPt.res_ext, GlobalTheory.FlagTan.evR_frMap hf.1 hz] at h1
    exact φ.toRingHom.injective (a₁ := evC hG Z f) (a₂ := 0) (by rw [map_zero]; exact h1)
  · intro h0 S _ _ y hy
    letI := GlobalTheory.FieldBC.resAlg hle S
    rw [hBC.2 S (fun _ => rfl) y]
    refine (genVal_eq_zero_iff E H Dw l Xo c Z _ f hf').1 h0 S (y.res hle (fun _ => rfl)) (fun s => ?_)
    rw [← ptF_res hle (fun _ => rfl) y]
    have := hy s
    rw [heC Z] at this
    exact this
end GlobalTheory.CompBC
