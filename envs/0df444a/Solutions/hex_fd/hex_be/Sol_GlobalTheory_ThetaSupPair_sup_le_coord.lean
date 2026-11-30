-- Prove2me | solution 1 for GlobalTheory.ThetaSupPair.sup_le_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:15:08.335838+00:00
-- url     : https://prove2.me/submissions/96fc83ed-ee47-4005-95f5-ab0102882581

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Theorems.hex_b7.hex_42.Thm_GlobalTheory_ThetaSupPair_sup_le_euclidean
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory
namespace GlobalTheory.ThetaSupPair
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) [μ.IsAddHaarMeasure] (ι : Type) [Fintype ι]
    (φ : W ≃L[ℂ] EuclideanSpace ℂ ι) (A : AddSubgroup W) (v : ℝ)
    (hv : 1 ≤ v) (hmin : ∀ x ∈ A, x ≠ 0 → 1 / v ≤ ‖φ x‖ ^ 2)
    (hspan : Submodule.span ℝ (A : Set W) = ⊤)
    (hdual : ∀ x, x ∈ A ↔ ∀ y ∈ A, ∃ m : ℤ, (inner ℂ (φ y) (φ x)).im = m)
    (G : W → ℂ) (hG : Differentiable ℂ G)
    (hper : ∀ x ∈ A, ∀ z, ‖G (z + x)‖ ^ 2 * Real.exp (-Real.pi * ‖φ (z + x)‖ ^ 2) =
      ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖φ z‖ ^ 2)) :
    (∃ Fd : Set W, IsAddFundamentalDomain A Fd μ) ∧
      ∀ Fd : Set W, IsAddFundamentalDomain A Fd μ →
      ∀ z, ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖φ z‖ ^ 2) ≤
        3 * (2 * (Fintype.card ι : ℝ) * v + 1) ^ Fintype.card ι *
          ⨍ w in Fd, ‖G w‖ ^ 2 * Real.exp (-Real.pi * ‖φ w‖ ^ 2) ∂μ := by
  set A' : AddSubgroup (EuclideanSpace ℂ ι) := A.map φ.toLinearEquiv.toAddEquiv.toAddMonoidHom
    with hA'
  have hmem : ∀ x, x ∈ A' ↔ φ.symm x ∈ A := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨_, h, by simp⟩
  obtain ⟨⟨F0, hF0⟩, hB⟩ := sup_le_euclidean ι A' v hv
    (by
      intro x hx h0
      have := hmin _ ((hmem x).1 hx) (by simpa using h0)
      simpa using this)
    (by
      have : (A' : Set (EuclideanSpace ℂ ι)) =
          (φ.toLinearEquiv.toLinearMap.restrictScalars ℝ) '' (A : Set W) := rfl
      rw [this, ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
      exact φ.surjective)
    (by
      intro x
      rw [hmem, hdual]
      constructor
      · intro h y hy
        simpa using h _ ((hmem y).1 hy)
      · intro h y hy
        simpa using h (φ y) ((hmem _).2 (by simpa using hy)))
    (fun w => G (φ.symm w)) (hG.comp φ.symm.differentiable)
    (by
      intro x hx z
      have := hper _ ((hmem x).1 hx) (φ.symm z)
      simpa using this)
  let e : EuclideanSpace ℂ ι ≃ᵐ W := φ.symm.toHomeomorph.toMeasurableEquiv
  let ν : Measure W := Measure.map e volume
  haveI : ν.IsAddHaarMeasure :=
    (φ.symm.toContinuousAddEquiv).isAddHaarMeasure_map volume
  have hν : ν = Measure.addHaarScalarFactor ν μ • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  have hc : Measure.addHaarScalarFactor ν μ ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ).ne'
  have hmp : MeasurePreserving e volume ν := ⟨e.measurable, rfl⟩
  have h1 : ν ≪ μ := by rw [hν]; exact Measure.smul_absolutelyContinuous
  have h2 : μ ≪ ν := by
    rw [hν]; exact Measure.absolutelyContinuous_smul (by exact_mod_cast hc)
  let ε : A ≃ A' :=
    { toFun := fun x => ⟨φ x, (hmem _).2 (by simp)⟩
      invFun := fun x => ⟨φ.symm x, (hmem _).1 x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  constructor
  · refine ⟨e '' F0, IsAddFundamentalDomain.mono ?_ h2⟩
    refine hF0.image_of_equiv e.toEquiv (hmp.symm e).quasiMeasurePreserving ε ?_
    intro g x
    change φ.symm (φ g + x) = g + φ.symm x
    simp
  · intro Fd hFd z
    have hFd' : IsAddFundamentalDomain A' (e ⁻¹' Fd) volume := by
      refine (hFd.mono h1).preimage_of_equiv hmp.quasiMeasurePreserving ε.bijective ?_
      intro g x
      change φ.symm (φ g + x) = g + φ.symm x
      simp
    have := hB _ hFd' (φ z)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have h3 : ⨍ w in Fd, ‖G w‖ ^ 2 * Real.exp (-Real.pi * ‖φ w‖ ^ 2) ∂μ =
        ⨍ w in Fd, ‖G w‖ ^ 2 * Real.exp (-Real.pi * ‖φ w‖ ^ 2) ∂ν := by
      rw [hν, setAverage_eq, setAverage_eq, Measure.restrict_smul, integral_smul_nnreal_measure,
        measureReal_nnreal_smul_apply]
      have : ((Measure.addHaarScalarFactor ν μ : NNReal) : ℝ) ≠ 0 := by exact_mod_cast hc
      simp only [smul_eq_mul, NNReal.smul_def, mul_inv]
      field_simp
    rw [h3, setAverage_eq, setAverage_eq, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
    congr 2
    · rw [Measure.real, Measure.real, e.map_apply]
    · ext w
      change _ = ‖G (φ.symm w)‖ ^ 2 * Real.exp (-Real.pi * ‖φ (φ.symm w)‖ ^ 2)
      simp
end GlobalTheory.ThetaSupPair
