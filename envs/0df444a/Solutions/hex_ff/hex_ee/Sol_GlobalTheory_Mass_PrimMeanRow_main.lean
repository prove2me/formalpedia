-- Prove2me | solution 1 for GlobalTheory.Mass.PrimMeanRow.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T05:44:16.581163+00:00
-- url     : https://prove2.me/submissions/d1d71ffa-3ae8-4d11-8b37-28edc8a96384

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_40.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticesMoveWithIsometries
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_e0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditive
import Definitions.hex_1a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatInIsLattice
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_76.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherrStatement
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_f5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeMassRatioStatement
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountPrimitiveSublatticesOverGenus
import Theorems.hex_37.hex_ac.Thm_GlobalTheory_Mass_PrimMeanRow_num_mid
import Theorems.hex_8e.hex_ef.Thm_GlobalTheory_Mass_PrimMeanRow_num_top
import Theorems.hex_1b.hex_90.Thm_GlobalTheory_Mass_PrimMeanRow_disc_of_equiv
import Theorems.hex_8f.hex_9f.Thm_GlobalTheory_Mass_PrimMeanRow_finrank_E
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_Mass_PrimMeanRow_fDeg_E
import Theorems.hex_1e.hex_67.Thm_GlobalTheory_Mass_PrimMeanRow_vInv_E
import Theorems.hex_03.hex_b5.Thm_GlobalTheory_Mass_PrimMeanRow_one_le_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_04.hex_82.Thm_GlobalTheory_Mass_FewOrbits_main
import Theorems.hex_91.hex_ce.Thm_GlobalTheory_Mass_FewOrbits_nondeg
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_e1.hex_ac.Thm_GlobalTheory_Mass_Glue_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Mass_MaxFormula_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_44.hex_70.Thm_GlobalTheory_Mass_PrimCount_main
import Theorems.hex_b8.hex_90.Thm_GlobalTheory_Mass_PrimDisc_main
import Theorems.hex_ce.hex_82.Thm_GlobalTheory_Mass_PrimDisc_nondeg
import Theorems.hex_5d.hex_92.Thm_GlobalTheory_Mass_PrimMean_main
import Theorems.hex_e6.hex_81.Thm_GlobalTheory_Mass_PrimMove_main
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_Mass_RowPerpMass_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_Mass_SameBad_main
import Theorems.hex_49.hex_42.Thm_GlobalTheory_Mass_ShortVector_main
import Theorems.hex_3b.hex_36.Thm_GlobalTheory_Mass_ShortVector_nondeg
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_Mass_SpaceMass_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Mass_StabSplit_main
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_MaxLatExpo_main
import Theorems.hex_59.hex_77.Thm_GlobalTheory_MaxLatLam_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main
import Theorems.hex_92.hex_d3.Thm_GlobalTheory_T_exists_orthonormalLattice_of_unimodular_landherr
import Theorems.hex_a2.hex_e3.Thm_GlobalTheory_T_mass_rowLattice_orthogonal_split_prime
import Theorems.hex_cf.hex_ad.Thm_GlobalTheory_T_maximalHermitianLattice_massRatio
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.PrimMeanRow
namespace GlobalTheory.Mass.PrimMeanRow
theorem _root_.solution : ∀ c₀ : ℝ, 0 < c₀ → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A : ℝ), c₀ ≤ Cl → UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro c₀ hc₀
  refine ⟨max 16 (1 / c₀), fun C hC D large₂ u u' C' Cl Cg cb Cu cT CT C0 A hCl => ?_⟩
  letI := D.host.cmStar
  intro hyp F0 he hz Λ hΛ reps hreps s hs2 hsk de hde HH hHH
  have hC1 : 16 ≤ C := le_trans (le_max_left _ _) hC
  have hC2 : 1 / c₀ ≤ C := le_trans (le_max_right _ _) hC
  have hK : IsCMUnram D.host.E := D.sp.cm.cmUnram
  obtain ⟨⟨hS0, -, -⟩, ⟨-, hTp, -, -, -, hTs, -⟩, -⟩ := hyp
  have hrd : Real.log D.host.rdE ≤ large₂.sc.L / Cl := hS0.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 ≤ large₂.sc.L := Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _
  have hrd' : Real.log D.host.rdE ≤ large₂.sc.L / c₀ := hrd.trans (by gcongr)
  obtain ⟨⟨hPD, hrk⟩, hrow⟩ := GlobalTheory.Mass.RowPerp.main D u F0 he hz
  obtain ⟨hint, hcyc⟩ := hrow Λ hΛ
  have hM := (GlobalTheory.T.mass_rowLattice_orthogonal_split_prime D u F0 he hz hTp hTs Λ hΛ).2
  have hs := (D.sp.X 0).herm
  have hgen := (GlobalTheory.Mass.CyclicGenus.main _ _ _ hK hs (D.sp.X 0).nondeg _ hTp hTs).2
  generalize Lat.L0X D Λ (lf D F0) = L₀ at *
  set h := (D.sp.X 0).hT with hh
  obtain ⟨hm1, hm2, hst, -, hsum⟩ := GlobalTheory.Mass.GenusOrb.main _ _ h hK hs hPD L₀ hint.1
  have hmem : ∀ L ∈ genus h L₀, IsIntLat h L ∧ discN h L = Lat.Tu D u ^ (2 * D.R.f) ∧
      (∃ t : Finset (D.sp.X 0).V, t.card ≤ 1 ∧
        dual h L = L ⊔ Submodule.span (𝓞 D.host.E) (t : Set (D.sp.X 0).V)) := fun L hL => by
    obtain ⟨a, ⟨e⟩⟩ := (hgen L₀ L hint hcyc).1 hL
    obtain ⟨b, c⟩ := disc_of_equiv h L _ e
    exact ⟨a, by rw [b, finrank_E], ((GlobalTheory.Mass.DetAgree.main _ _ h hK hs hPD L a).2.2.2.1 1).1 c⟩
  have hlhs : (∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL h L') : ℝ))⁻¹ *
      (Cnt.cntPrim h L' (D.R.k - s) de : ℝ≥0∞)) =
      orbSum (isom h) (genus h L₀) (fun L => (((primSp h L (D.R.k - s) (de ^ 2)).encard : ℕ∞) : ℝ≥0∞)) := by
    rw [← hsum reps _ hreps fun g M => by
      rw [(GlobalTheory.Mass.PrimMove.main _ _ h hK hs (D.sp.X 0).nondeg g M ⊥ _ _).2]]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(GlobalTheory.Mass.DetAgree.main _ _ h hK hs hPD M (hmem M (hreps.1 M hM)).1).2.2.1]
  rw [hlhs]
  have hf : 1 ≤ D.R.f := by
    have h0 : 0 < D.R.n := D.R.ord_pos
    have h1 : D.R.f = 2 * D.R.n := rfl
    omega
  have hf' : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf
  have hde' : (1 : ℝ) ≤ de := by exact_mod_cast hde
  have hde2 : 1 ≤ de ^ 2 := Nat.one_le_pow _ _ hde
  have hN : 1 ≤ Cnt.NT D u := one_le_pow₀ (by exact_mod_cast hTp.one_le)
  have hU := GlobalTheory.Mass.StdMass.main _ hK
  by_cases hmid : s ≤ D.R.k - 2
  · have H := GlobalTheory.Mass.PrimMean.main GlobalTheory.T.maximalHermitianLattice_massRatio _ _ h hK hs hPD (GlobalTheory.T.exists_orthonormalLattice_of_unimodular_landherr _ hK) (D.R.k - s) s (by omega)
      (by omega) (by omega) _ _ _ (hU (D.R.k - s)).1 (hU (D.R.k - s)).2.1 _ _ _ (hU s).1 (hU s).2.1 (de ^ 2) _ hde2
      (Nat.one_le_pow _ _ hTp.pos) _ hst hmem
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : D.R.k - s + s = D.R.k := by omega
    have H2 := num_mid _ _ _ (mass h L₀) de _ C D.R.f (D.R.k - s) s (hU (D.R.k - s)).2.2.1.le (hU s).2.2.1.le
      (hU D.R.k).2.2.1 hde' hN hC1 hf' hs2 (by rw [e1]; exact hM)
    rw [e1] at H2
    have e2 : ((Lat.Tu D u ^ (2 * D.R.f) : ℕ) : ℝ) = Cnt.NT D u ^ 2 := by
      rw [Cnt.NT, ← pow_mul, mul_comm D.R.f]; push_cast; rfl
    rw [e2, finrank_E, Cnt.XiS, Cnt.Xi, if_pos ⟨hs2, hmid⟩]
    push_cast
    exact H2
  · have hk : 1 ≤ D.R.k := by omega
    have H2 := num_top c₀ C large₂.sc.L D.host.rdE HH de (Cnt.NT D u) (C * s + C * Real.log D.R.f) D.R.k D.R.m D.R.f
      hc₀ hC1 hC2 hL (one_le_rdE D) hrd' hk (le_trans one_le_two D.R.two_le_m) hHH hde' hN
      (by have := Real.log_nonneg hf'; positivity)
    obtain ⟨o1, o2, -⟩ := GlobalTheory.Mass.OrbMono.main (isom h) (Submodule (𝓞 D.host.E) (D.sp.X 0).V)
    refine (o1 _ _ _ (fun _ => ENNReal.ofReal ((9 * D.host.rdE) ^ (D.R.k * D.R.f) * (de : ℝ) ^ D.R.k))
      subset_rfl fun L hL => ?_).trans ?_
    · obtain ⟨p1, p0⟩ := GlobalTheory.Mass.PrimCount.main _ _ h hK hs hPD L (hmem L hL).1 _ hde2
      rcases (by omega : D.R.k - s = 1 ∨ D.R.k - s = 0) with e | e
      · rw [e]
        refine p1.trans (le_of_eq ?_)
        rw [vInv_E, fDeg_E, hrk]
        congr 2
        push_cast
        rw [← Real.rpow_natCast (de : ℝ) 2, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (de : ℝ) D.R.k]
        congr 1; push_cast; ring
      · rw [e]
        refine le_trans (b := 1) (by exact_mod_cast p0) (ENNReal.one_le_ofReal.2 ?_)
        have := one_le_rdE D
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hde')
    · rw [o2, ← hm1, mul_comm, ← ENNReal.ofReal_mul hm2.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hm2.le)
      rw [Cnt.XiS, Cnt.Xi, if_neg (fun a => hmid a.2), if_pos (by omega)]
      exact H2
end GlobalTheory.Mass.PrimMeanRow
