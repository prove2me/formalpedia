-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_Z2_proof_98e1cf618338
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:13:06.48753+00:00
-- url     : https://prove2.me/submissions/6c0d6639-f18d-4f3b-a977-cfe241ac5a05

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_eb.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsSmallOfArVolPPos
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_97.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_ImportsBis
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_b6.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
import Theorems.hex_69.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_5c.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBig_of_moriwakiBig_a96c93a9165f
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_27.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_proof_1a53106a6849
import Theorems.hex_c6.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_exists_gt_of_lt_f335ef322597
import Theorems.hex_00.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_exists_small_section_of_arithmeticVolume_pos_14c083c343c4
import Theorems.hex_06.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isConjInvariantH_twist_a0337fd2b11d
import Theorems.hex_81.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isSemipositiveRel_twist_9a5c6caa874f
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isSmoothHerm_twist_ebe1d6205211
import Theorems.hex_3a.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_nefOnFibres_twist_28922df68a20
import Theorems.hex_68.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_proof_659440c71541
import Theorems.hex_2a.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_proof_3326d405f9e2
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_5e.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_proof_9e1d62452371
import Theorems.hex_19.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af
import Theorems.hex_e0.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_proof_87ad698f8998
import Theorems.hex_e2.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopConstantTwist_proof_a1c9cf0d204c
import Theorems.hex_17.hex_75.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_full_25668629ca13
import Theorems.hex_12.hex_18.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveComplexPoint_full_e5b7437fc745
import Theorems.hex_ef.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isMultiHomog_one_7428d9f2b20c
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_8a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_one_0a1e8350c35d
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
import Theorems.hex_c9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegree_full_f938816fbbe2
import Theorems.hex_94.hex_36.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralZeroLowerNE_proof_865dae93a4ea
import Theorems.hex_ac.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Telescope_proof_1fa19b0518b8
import Theorems.hex_f6.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_one
import Theorems.hex_64.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_one
import Theorems.hex_67.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_metricChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
noncomputable section
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace Z2
theorem _root_.solution (hMo : MoriwakiBigStatement) : SuccessiveMinimaUpperBound := by
  have hG : ArithmeticVolumeBig.Statement := ArithmeticVolumeBig.of_moriwakiBig NefOnGenericOfSemipos.proof hMo
  have hT : TopConstantTwist.Statement := TopConstantTwist.proof
  have hM : BirationalModelExists.Statement := BirationalModelExists.proof
  have hS : SmallSectionPointHeight.Statement := SmallSectionPointHeight.proof SectionOrderAtPoint.proof
  have hfin : CurvePointsFinite.Statement := CurvePointsFinite.proof
  intro K _ ι _ P P0 D A e' F II hII har hP0 hsemi hnef hconj hF hdense
  have hA : IsSmoothHerm A := hsemi.1
  have : Nonempty K := har.1

  have hdeg : ∀ W : Ideal (MRing ι), IsArithVar W 1 → (0 : ℝ) < degC W := by
    intro W hW
    have : Finite (projPts W) := hfin K ι W hW
    obtain ⟨z, hz⟩ := IndefiniteRowSideFullHecke.HeightsSet.CurveComplexPoint.full K ι W hW
    have : Nonempty (projPts W) := ⟨Quot.mk _ ⟨z, hz⟩⟩
    have : 0 < Nat.card (projPts W) := Nat.card_pos
    exact_mod_cast this

  have hmc : ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∀ c : ℝ, II K ι W 1 ![A.tensor (constLine c)] =
      II K ι W 1 ![A] - ptsIntegral (e := 0) W (pot (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι))
        (fun _ => c) := by
    intro W hW c
    have h := metricChange K ι (II K ι) (hII K ι) W 0 ![] A (fun _ => c) (fun _ _ _ => rfl) hW
      (fun j => j.elim0) hA contDiffOn_const
    have e1 : ∀ B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι,
        (Fin.snoc (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) B : Fin (0 + 1) → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)
          = ![B] := fun B => by
      funext i
      fin_cases i
      rfl
    rw [e1, e1] at h
    exact h
  have hlow : ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∀ c : ℝ,
      c * degC W ≤ ptsIntegral (e := 0) W (pot (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)) (fun _ => c) := by
    intro W hW c
    exact PtsIntegralZeroLowerNE.proof K ι W _ (fun _ => c) c hW.2.1.2.1 (hfin K ι W hW)
      (fun _ _ _ _ => rfl) (fun _ _ => le_rfl)
  have h1P : (1 : MRing ι) ∉ P := fun h => har.2.1.1.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have hfun : ∀ B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι, (fun _ : Fin 1 => B) = ![B] := fun B => by
    funext i
    fin_cases i
    rfl
  rcases Nat.eq_zero_or_pos D with hD | hD
  ·
    subst hD
    obtain ⟨W, hWF, -⟩ := hdense 1 ⟨fun _ => 0, ReciprocityTheory.ChartRestriction.G.Geo.isMultiHomog_one⟩ h1P
    obtain ⟨hW, hPW, hle⟩ := hF W hWF
    have : P.IsPrime := har.2.1.1
    have hWP : P = W :=
      CurveIsOrbit.eq_of_le_of_ringKrullDim_eq (d := 1 + Fintype.card K) hPW har.2.2.2 hW.2.2.2
    rw [← hWP] at hle
    have htw : II K ι P 1 (fun _ => A.tensor (constLine e')) =
        II K ι P 1 (fun _ => A) - ((1 : ℕ) : ℝ) * e' * geomDeg P A 0 := hT K ι P 0 A e' II hII har hA
    rw [hfun, hfun] at htw
    have hm := hmc P har e'
    have hl := hlow P har e'
    show II K ι P 1 (fun _ => A) ≤ ((1 : ℕ) : ℝ) * e' * geomDeg P A 0
    rw [hfun]
    push_cast at htw ⊢
    linarith
  ·
    obtain ⟨Ω, _, y, hyP, hbir⟩ := hM K ι P (D + 1) har
    subst hyP
    by_contra hlt
    push Not at hlt
    obtain ⟨e'', hgt, htop⟩ := exists_gt_of_lt (N := ((D + 1 : ℕ) : ℝ)) (by positivity) hlt
    have htw := hT K ι (mCoordIdeal y) D A e'' II hII har hA
    have hvol := hG K ι Ω y D (A.tensor (constLine e'')) P0 II hD hII har hbir hP0
      (isSemipositiveRel_twist hsemi e'') (nefOnFibres_twist hnef e'') (isConjInvariantH_twist hconj e'')
    have hpos : 0 < arVolP (IsSmallH (mCoordIdeal y) y (A.tensor (constLine e'')))
        (chartLat y (A.tensor (constLine e'')).a) 1 D := by
      linarith
    obtain ⟨τ, hτ, s, hsL, hs0, hsm⟩ := exists_small_section_of_arithmeticVolume_pos hpos
    obtain ⟨f, hfh, hfP, hfW⟩ := hS K ι Ω y D (A.tensor (constLine e'')) τ s II hII har hbir
      (isSmoothHerm_twist hA e'') hτ (SmallSectionPointHeight.chartLat_le_chartLatNm _ _ _ hsL) hs0 hsm
    obtain ⟨W, hWF, hfW'⟩ := hdense f hfh hfP
    obtain ⟨hW, hPW, hle⟩ := hF W hWF
    have h0 := hfW W hW hPW hfW'
    have hm := hmc W hW e''
    have hl := hlow W hW e''
    have hd := hdeg W hW
    nlinarith [mul_pos (sub_pos.mpr hgt) hd]
end Z2
end GroundTheory.Heights₂.Heights.ForSecondHalf
