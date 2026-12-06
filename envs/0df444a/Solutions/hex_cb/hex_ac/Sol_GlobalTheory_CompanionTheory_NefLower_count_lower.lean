-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NefLower.count_lower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:10.051613+00:00
-- url     : https://prove2.me/submissions/5696bb68-4998-4c1e-b01e-6b584e02cf68

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_d5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSubEqChartSecOver
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Definitions.hex_e6.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KleimanInputUniverseZero
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
import Definitions.hex_95.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaNum
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_c8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQMono
import Definitions.hex_dc.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankLeAddOfMem
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_CompanionTheory_NefLower_chartLatQ_eq_secOver
import Theorems.hex_d8.hex_a5.Thm_GlobalTheory_CompanionTheory_NefLower_num_lower
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_c6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_relDim_eq_natCast_iff_cb89d927b72d
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_43.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_coord_ne_zero_of_not_mem_7111526e5e72
import Theorems.hex_b3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_genIdeal_eq_65dfd2d0e700
import Theorems.hex_e9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_nefOnF_of_nefOnGenericDeg_f1663164e24a
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_a1.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_proof_3d75b7dc6f44
import Theorems.hex_bc.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_92.hex_7a.Thm_PositivityTheory_HtPt_Siub_exists_multilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefLower
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem solution (hK : VeryAmpleNefPlusAmple.Statement) (hS : SectionCount.Statement)
    (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (d : ℕ) (a : K → ℤ) (hV : IsArithVar (mCoordIdeal y) (d + 1 + 1))
    (hN : NefOnGenericDeg (mCoordIdeal y) a) (δ : ℚ) (hδ : 0 < δ) :
    ∃ (a₀ : ℕ) (C : ℝ), 1 ≤ a₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) - (δ : ℝ)) * (a₀ : ℝ) ^ (d + 1) * (n : ℝ) ^ (d + 1) /
          ((d + 1).factorial : ℝ) - C * (n : ℝ) ^ d ≤
        (Module.finrank ℚ (chartLatQ y (((n * a₀ : ℕ) : ℤ) • a) 1) : ℝ) := by
  let _ : DecidableEq K := fun x y => Classical.propDecidable (x = y)
  have : Nonempty K := hV.1
  have hI : KH.genIdeal y = KH.mIdealOver ℚ y := LiftBirationalNef.genIdeal_eq y
  have hP := isProjVarF_map_of_isArithVar hV
  have hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := fun k =>
    (hV.2.1.2.2 k).imp fun i hi => LiftBirationalNef.coord_ne_zero_of_not_mem hi
  have hdim : FieldNumbers.relDim (KH.mIdealOver ℚ y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)) :=
    hI ▸ (FieldNumbers.CutRegular.relDim_eq_natCast_iff _ (d + 1)).2 hP.2
  have hnef : IsNef ℚ y a := fun W hW hle hW1 =>
    NefPlusAmpleDegree.nefOnF_of_nefOnGenericDeg hN W
      ⟨(Bridge.isMultiProjPrime_iff W).mp hW, (FieldNumbers.CutRegular.relDim_eq_natCast_iff W 1).1 hW1⟩
      (hI.le.trans hle)
  have hmodel := (SegreBase.proof ℚ K ι Ω y hnz).1
  have hdim' := (SegreDim.proof ℚ K ι Ω y hnz).trans hdim
  have hnef' := (SegreNef.proof SegreDim.proof SegreNum.proof ℚ K ι Ω y hnz a).2 hnef
  have hPr := isMultiProjPrime_mIdealOver (S := ℚ) (segreJoin y) hmodel.1
  obtain ⟨f, hf⟩ := PositivityTheory.HtPt.Siub.exists_multilinear (M := Unit ⊕ K → ℤ) (n := d + 1)
    (fun v => NumbersDVR.intNum ℚ (KH.mIdealOver ℚ (segreJoin y)) v)
    (FieldNumbers.IntNumAdd.full ℚ (Unit ⊕ K) _ (KH.mIdealOver ℚ (segreJoin y)) hPr.multiHomog
      hPr.relevant (d + 1) hdim')
  obtain ⟨t, ht, hlt⟩ := num_lower d f (pullDeg a) (baseDeg (Sum.inl ())) δ hδ
  obtain ⟨a₀, m, ha, hm, hva⟩ := hK (d + 1) ℚ _ _ Ω (segreJoin y) (Sum.inl ()) hmodel hdim'
    (pullDeg a) hnef' t ht
  have hmpos : 0 < m := by
    have ha' : (0 : ℚ) < a₀ := by exact_mod_cast ha
    have : (0 : ℚ) < m := by rw [hm]; exact mul_pos ha' ht
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hmpos.le
  have hr : 0 < r := by exact_mod_cast hmpos
  obtain ⟨C, hC⟩ := hS ℚ (Unit ⊕ K) _ Ω (segreJoin y) (Sum.inl ()) d
    (a₀ • pullDeg a + (r : ℤ) • baseDeg (Sum.inl ())) r hmodel hdim' hva (by omega)
  refine ⟨a₀, C, ha, fun n hn => ?_⟩
  have h1 := hC n hn
  have e : n • (a₀ • pullDeg (K₁ := Unit) a + (r : ℤ) • baseDeg (Sum.inl ()) - r • baseDeg (Sum.inl ())) =
      pullDeg (K₁ := Unit) (((n * a₀ : ℕ) : ℤ) • a) := by
    funext k
    cases k <;> simp [pullDeg]
    ring
  rw [e, (SegreBase.proof ℚ K ι Ω y hnz).2.1, ← chartLatQ_eq_secOver] at h1
  have hlt' := hlt a₀ (r : ℤ) ha hm
  rw [hf, hf, hf] at hlt'
  have hG : NumbersDVR.intNum ℚ (KH.mIdealOver ℚ (segreJoin y)) (fun _ : Fin (d + 1) => pullDeg a) =
      genDeg (mCoordIdeal y) (d + 1) a := by
    rw [SegreNum.proof ℚ K ι Ω y hnz (d + 1) (fun _ => a), ← hI]
    rfl
  rw [hG] at hlt'
  have hq : ((r : ℤ)) • baseDeg (K := Unit ⊕ K) (Sum.inl ()) = r • baseDeg (Sum.inl ()) := by
    rw [← natCast_zsmul]
  rw [← hq] at h1
  have hR : ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) - (δ : ℝ)) * (a₀ : ℝ) ^ (d + 1) ≤
      (NumbersDVR.intNum ℚ (KH.mIdealOver ℚ (segreJoin y))
        (fun _ : Fin (d + 1) => a₀ • pullDeg a + (r : ℤ) • baseDeg (Sum.inl ())) : ℝ) -
      ((d + 1 : ℕ) : ℝ) * (NumbersDVR.intNum ℚ (KH.mIdealOver ℚ (segreJoin y))
        (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ)
          (fun _ : Fin d => a₀ • pullDeg a + (r : ℤ) • baseDeg (Sum.inl ()))
          ((r : ℤ) • baseDeg (Sum.inl ()))) : ℝ) := by
    exact_mod_cast (Rat.cast_le (K := ℝ)).2 hlt'
  have hfac : (0 : ℝ) ≤ (n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hR hfac
  simp only [mul_div_assoc] at h1 ⊢
  linarith
