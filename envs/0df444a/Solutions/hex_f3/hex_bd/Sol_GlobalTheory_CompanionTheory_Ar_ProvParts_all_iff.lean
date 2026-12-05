-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProvParts.all_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:38:33.281373+00:00
-- url     : https://prove2.me/submissions/74569c43-f670-4e9a-bca7-aaa83c926530

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
import Definitions.hex_4a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwaki
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsRingHomComplex
import Theorems.hex_5c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_moriwaki
import Theorems.hex_76.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_ProvParts_an_iff
import Theorems.hex_a7.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_ProvParts_nineFree_iff
import Theorems.hex_d7.hex_50.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_G6ppB_of_moriwaki_f61d2cf332c6
import Theorems.hex_e9.hex_94.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_heightsNonneg_shift_cd9160311f73
import Theorems.hex_e1.hex_56.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_zcomb_fsH_a_b208a7fbdf0d
import Theorems.hex_c6.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_Cond_06db5f50b039
import Theorems.hex_1d.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_full_0b90dcaf36ba
import Theorems.hex_eb.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_proof_5a27c86745dc
import Theorems.hex_19.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenericFibreVar_full_9547d6b94965
import Theorems.hex_8e.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_le_nm_5811ed891d60
import Theorems.hex_02.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
import Theorems.hex_49.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_constShift_d656a3f6555d
import Theorems.hex_5d.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
import Theorems.hex_dc.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_proof_b69ac5c283db
import Theorems.hex_06.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultiDegreePositive_proof_c0b313e6d2ad
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_36.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbMonomial_proof_ea1e073887b7
import Theorems.hex_5b.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_nefOnFibres_of_nonneg_f3b0ade68801
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_9e.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_one_06cc7fb4afff
import Theorems.hex_91.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_proof_02c01d2f651c
import Theorems.hex_f6.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreDimGe_full_0ba9c1762e66
import Theorems.hex_ba.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreHilb_full_cea41599611c
import Theorems.hex_b3.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegrePrime_full_79e0c2038071
import Theorems.hex_6b.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d
import Theorems.hex_fc.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_exists_coord_ne_zero_88ee2958017e
import Theorems.hex_f4.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_secM_le_chartLat_53806c707f73
import Theorems.hex_71.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc
import Theorems.hex_64.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_fsH_ddc736122d9a
import Theorems.hex_d8.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_zcomb_e48857b74d27
import Theorems.hex_e5.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_tendsto_fam_zcomb_bc72187b69b1
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem MultiDegreePositive.full : GroundTheory.Heights₂.Heights.HilbertSamuel.MultiDegreePositive.Statement :=
  GroundTheory.Heights₂.Heights.HilbertSamuel.MultiDegreePositive.proof SegrePrime.full SegreHilb.full SegreDimGe.full
end GroundTheory.Heights₂.Heights.HilbertSamuel
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem GenDegAmple.full : GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple.Statement :=
  GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple.proof GenericFibreVar.full MultiDegreePositive.full
end GroundTheory.Heights₂.Heights.HilbertSamuel
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem PerturbMonomial.full : GroundTheory.Heights₂.Heights.HilbertSamuel.PerturbMonomial.Statement :=
  GroundTheory.Heights₂.Heights.HilbertSamuel.PerturbMonomial.proof GenDegAmple.full
end GroundTheory.Heights₂.Heights.HilbertSamuel
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem upperNm_of_moriwaki (hM : MoriwakiHSStatement) (hPk : PackingStatement) {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a : K → ℕ)
    (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem) (q : ℕ) (hD : 1 ≤ D)
    (hII : IsIntersectionSystem II) (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y)
    (ha : A.a = fun k => (a k : ℤ)) (hP0 : P0 ≤ mCoordIdeal y) (hsemi : IsSemipositiveRel P0 (mCoordIdeal y) A)
    (hmon : MonomialsBounded (mCoordIdeal y) A a) (hconj : IsConjInvariantH A) (hq : 1 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      smallSectionCount (IsSmallH (mCoordIdeal y) y (HermLine.zcomb A (fsH ι) q 1))
          (chartLatNm y (HermLine.zcomb A (fsH ι) q 1).a) n ≤
        (II K ι (mCoordIdeal y) (D + 1) (fun _ => HermLine.zcomb A (fsH ι) q 1) + ε) *
          ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
  set B := HermLine.zcomb A (fsH ι) q 1 with hBdef
  have : CharZero Ω := UpperNormalisation.charZero_of_isArithVar har
  set F : ℝ := ((D + 1).factorial : ℝ) with hF
  have hFpos : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  have hsg : IsSmallGeneratedDatum P0 y D B :=
    PerturbMonomial.full K ι Ω y D a A P0 q hD har hb ha hP0 hsemi hmon hq
  have hBconj : IsConjInvariantH B := isConjInvariantH_zcomb hconj isConjInvariantH_fsH _ _

  set b : K → ℕ := fun k => q * a k + 1 with hbdef
  have hBa' : B.a = fun k => (b k : ℤ) := funext fun k => zcomb_fsH_a A ha q k
  have hb1 : ∀ k, 1 ≤ b k := fun k => Nat.le_add_left 1 _

  obtain ⟨k0, c, hc, hc0, hcs⟩ :=
    Closed.ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cond K ι Ω y b hb1 (UpperNormalisation.exists_coord_ne_zero har) hb
  obtain ⟨qg, w, hw, hgen, hwsm⟩ := hsg.gen
  have hcy : aeval y c ∈ chartLat y B.a k0 :=
    UpperNormalisation.secM_le_chartLat y B.a k0 (d := fun κ => k0 * b κ) (fun κ => by rw [hBa']; push_cast; ring)
      (Submodule.subset_span ⟨c, hc, rfl⟩)
  obtain ⟨Cc, hCc⟩ := SectionBounded.proof K ι Ω y B qg w hw hgen hwsm k0 (aeval y c) hcy

  set Ib := II K ι (mCoordIdeal y) (D + 1) (fun _ => B) with hIb
  set G := geomDeg (mCoordIdeal y) B D with hG
  set η : ℝ := ε / (4 * (((D : ℝ) + 1) * (|G| + 1))) with hηdef
  have hη : 0 < η := by positivity
  set B' := HermLine.constShift B (-η) with hB'def
  have hB'a : B'.a = B.a := constShift_a B (-η)
  have hB'h : ∀ z, B'.h z = Real.exp η * B.h z := fun z => by
    show B.h z * Real.exp (-(-η)) = _
    rw [neg_neg, mul_comm]
  have hB'semi : IsSemipositiveRel P0 (mCoordIdeal y) B' := Mono.semipos_constShift hsg.semipos (-η)
  have hB'sm : IsSmoothHerm B' := hB'semi.1
  obtain ⟨hfin, -⟩ := hPk K ι Ω y D B' (chartLat y B'.a) har hb hB'sm (fun τ => Mono.chartLat_le_nm y B'.a τ)

  have hMor := hM K ι Ω y D B' P0 II hII har hb hP0 hB'semi (Mono.conj_constShift hBconj (-η))
    (ProjLine.nefOnFibres_of_nonneg _ _ fun k => by rw [hB'a, hBa']; positivity)
    (NefOnGenericOfSemipos.proof K ι _ P0 B' hP0 hB'semi)
    (heightsNonneg_shift hsemi.1 ha hmon q hη.le II hII)
  have hCS := ConstantShift.full K ι (II K ι) (mCoordIdeal y) D B (-η) (hII K ι) har hsg.semipos.1
  have hI' : II K ι (mCoordIdeal y) (D + 1) (fun _ => B') ≤ Ib + ε / 4 := by
    rw [hCS]
    have h1 : ((D : ℝ) + 1) * η * G ≤ ((D : ℝ) + 1) * η * (|G| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self G).trans (by linarith)) (by positivity)
    have h2 : ((D : ℝ) + 1) * η * (|G| + 1) = ε / 4 := by
      rw [hηdef]; field_simp
    linarith
  set v : ℕ → ℝ := fun n => smallSectionCount (IsSmallH (mCoordIdeal y) y B') (chartLat y B'.a) n /
    ((n : ℝ) ^ (D + 1) / F) with hv
  have hev1 : ∀ᶠ m in atTop, v m < Ib + ε / 2 :=
    hMor.eventually (gt_mem_nhds (by linarith))

  have hcmp : ∀ n : ℕ, Cc ≤ Real.exp (η * ((n + k0 : ℕ) : ℝ)) →
      smallSectionCount (IsSmallH (mCoordIdeal y) y B) (chartLatNm y B.a) n ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y B') (chartLat y B'.a) (n + k0) := by
    intro n hCn
    refine Mono.smallSectionCount_le_of_injOn (Q := fun m => IsSmallH (mCoordIdeal y) y B' (m + k0))
      (La' := fun m => chartLat y B'.a (m + k0)) (fun s => aeval y c * s)
      (fun s _ t _ hst => mul_left_cancel₀ hc0 hst) (fun s hs hsm => ⟨?_, ?_⟩) (hfin (n + k0))
    · have hs' : s ∈ chartLatNm y (fun κ => (b κ : ℤ)) n := by rw [← hBa']; exact hs
      have := hcs n s hs'
      show aeval y c * s ∈ chartLat y B'.a (n + k0)
      rw [hB'a]
      exact UpperNormalisation.secM_le_chartLat y B.a (n + k0) (fun κ => by rw [hBa']; push_cast; ring) this
    · intro dg dh g h z hg hh hd he hz
      rw [hB'a] at hd
      have hch : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (c * h) ((fun κ => k0 * b κ) + dh) := SectionBounded.homog_mul hc hh
      have h1 := hsm dg ((fun κ => k0 * b κ) + dh) g (c * h) z hg hch
        (fun κ => by simp only [Pi.add_apply]; push_cast; rw [hd κ, hBa']; push_cast; ring)
        (by rw [he, map_mul]; ring) hz
      have h2 := hCc (fun κ => k0 * b κ) 0 c 1 z hc SectionBounded.homog_one
        (fun κ => by simp only [Pi.zero_apply]; rw [hBa']; push_cast; ring) (by rw [map_one, mul_one]) hz
      rw [map_one, map_one, norm_one, mul_one] at h2
      have hBz : 0 ≤ B.h z := (B.pos z hz.1).le
      rw [map_mul, eval_mul, norm_mul] at h1
      rw [hB'h, mul_pow, ← Real.exp_nat_mul, pow_add]
      have hhn : 0 ≤ ‖eval z (map (Int.castRingHom ℂ) h)‖ * B.h z ^ n := by positivity
      calc ‖eval z (map (Int.castRingHom ℂ) g)‖
          ≤ ‖eval z (map (Int.castRingHom ℂ) c)‖ * ‖eval z (map (Int.castRingHom ℂ) h)‖ * B.h z ^ n := h1
        _ ≤ Cc * B.h z ^ k0 * ‖eval z (map (Int.castRingHom ℂ) h)‖ * B.h z ^ n := by
          rw [mul_assoc, mul_assoc (Cc * _)]
          exact mul_le_mul_of_nonneg_right h2 hhn
        _ ≤ Real.exp (η * ((n + k0 : ℕ) : ℝ)) * B.h z ^ k0 * ‖eval z (map (Int.castRingHom ℂ) h)‖ *
            B.h z ^ n := by
          gcongr
        _ = _ := by
          rw [show ((n + k0 : ℕ) : ℝ) * η = η * ((n + k0 : ℕ) : ℝ) from mul_comm _ _]
          ring

  have hlim : Tendsto (fun n : ℕ => (Ib + ε / 2) * (1 + (k0 : ℝ) / n) ^ (D + 1)) atTop (𝓝 (Ib + ε / 2)) := by
    have h0 : Tendsto (fun n : ℕ => (k0 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow (D + 1) |>.const_mul (Ib + ε / 2)
  have hev3 : ∀ᶠ n : ℕ in atTop, (Ib + ε / 2) * (1 + (k0 : ℝ) / n) ^ (D + 1) < Ib + ε :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop, v (n + k0) < Ib + ε / 2 :=
    (tendsto_add_atTop_nat k0).eventually hev1
  have hevC : ∀ᶠ n : ℕ in atTop, Cc ≤ Real.exp (η * ((n + k0 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (⌈|Cc| / η⌉₊)] with n hn
    have h1 : |Cc| / η ≤ ((n + k0 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈|Cc| / η⌉₊ ≤ n + k0 by omega))
    have h2 : |Cc| ≤ η * ((n + k0 : ℕ) : ℝ) := by rw [div_le_iff₀ hη] at h1; linarith
    have h3 := Real.add_one_le_exp (η * ((n + k0 : ℕ) : ℝ))
    linarith [le_abs_self Cc]
  filter_upwards [hev2, hev3, hevC, eventually_ge_atTop 1] with n h2 h3 hC hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmpos : (0 : ℝ) < ((n + k0 : ℕ) : ℝ) ^ (D + 1) / F := by
    have : (0 : ℝ) < ((n + k0 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k0 by omega)
    positivity
  have hcount : smallSectionCount (IsSmallH (mCoordIdeal y) y B') (chartLat y B'.a) (n + k0) ≤
      (Ib + ε / 2) * (((n + k0 : ℕ) : ℝ) ^ (D + 1) / F) := by
    have := h2
    rw [hv] at this
    dsimp only at this
    rw [div_lt_iff₀ hmpos] at this
    exact this.le
  have hratio : ((n + k0 : ℕ) : ℝ) ^ (D + 1) = (1 + (k0 : ℝ) / n) ^ (D + 1) * (n : ℝ) ^ (D + 1) := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp
  calc smallSectionCount (IsSmallH (mCoordIdeal y) y B) (chartLatNm y B.a) n
      ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y B') (chartLat y B'.a) (n + k0) := hcmp n hC
    _ ≤ (Ib + ε / 2) * (((n + k0 : ℕ) : ℝ) ^ (D + 1) / F) := hcount
    _ = ((Ib + ε / 2) * (1 + (k0 : ℝ) / n) ^ (D + 1)) * ((n : ℝ) ^ (D + 1) / F) := by
      rw [hratio]; ring
    _ ≤ (Ib + ε) * ((n : ℝ) ^ (D + 1) / F) :=
      mul_le_mul_of_nonneg_right h3.le (by positivity)
end
end GroundTheory.Heights₂.Heights.ForSecondHalf
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem NefBundleMoriwaki.of_moriwaki (hM : MoriwakiHSStatement) (hPk : PackingStatement) : ArithmeticHilbertSamuelUpperBound := by
  intro K _ ι _ Ω _ y D a A P0 II hD hII hY hbir ha hP0 hsemi hmon hconj
  have hS := MonomialShift.proof hPk
  set F : ℝ := ((D + 1).factorial : ℝ) with hF
  have hFpos : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  let f : ℕ → ℝ := fun τ =>
    smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ / ((τ : ℝ) ^ (D + 1) / F)
  show limsup f atTop ≤ II K ι (mCoordIdeal y) (D + 1) (fun _ => A)
  have hcnt : ∀ (B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (La : ℕ → AddSubgroup Ω) (τ : ℕ),
      0 ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y B) La τ := fun B La τ => by
    unfold smallSectionCount
    exact Real.log_natCast_nonneg _
  have hf0 : ∀ τ, 0 ≤ f τ := fun τ => div_nonneg (hcnt _ _ _) (div_nonneg (by positivity) hFpos.le)

  have key : ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → limsup f atTop ≤
      (II K ι (mCoordIdeal y) (D + 1) (fun _ => HermLine.zcomb A (fsH ι) q 1) + ε) / (q : ℝ) ^ (D + 1) := by
    intro q hq ε hε
    set B := HermLine.zcomb A (fsH ι) q 1 with hBdef
    set c := II K ι (mCoordIdeal y) (D + 1) (fun _ => B) + ε with hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (upperNm_of_moriwaki hM hPk y D a A P0 II q hD hII hY hbir ha hP0 hsemi hmon hconj hq ε hε)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hbound : ∀ᶠ τ : ℕ in atTop, f τ ≤ c / (q : ℝ) ^ (D + 1) * (1 + q / (τ : ℝ)) ^ (D + 1) := by
      filter_upwards [eventually_ge_atTop (q * N + 1)] with τ hτ
      have hτpos : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
      have hmod := Nat.mod_lt τ (show 0 < q by omega)
      have hqn : τ ≤ q * (τ / q + 1) := by
        have := Nat.div_add_mod τ q
        rw [Nat.mul_add, mul_one]; omega
      have hnN : N ≤ τ / q + 1 := by
        have : N ≤ τ / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
        omega
      have hnq : (((τ / q + 1 : ℕ) : ℝ)) * q ≤ τ + q := by
        have := Nat.div_mul_le_self τ q
        have h' : (τ / q + 1) * q ≤ τ + q := by rw [Nat.add_mul, one_mul]; omega
        exact_mod_cast h'
      have h1 : smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ ≤
          c * ((((τ / q + 1 : ℕ) : ℝ)) ^ (D + 1) / F) :=
        (hS K ι Ω y D a A P0 q τ (τ / q + 1) hY hbir ha hP0 hsemi hmon hq hqn).trans (hN _ hnN)
      have hc0 : 0 ≤ c := by
        have hpos : 0 < (((τ / q + 1 : ℕ) : ℝ)) ^ (D + 1) / F := by positivity
        exact (mul_nonneg_iff_of_pos_right hpos).mp ((hcnt _ _ _).trans h1)
      have hnle : (((τ / q + 1 : ℕ) : ℝ)) ≤ (τ + q) / q := by rw [le_div_iff₀ hqpos]; exact hnq
      have e : c / (q : ℝ) ^ (D + 1) * (1 + q / (τ : ℝ)) ^ (D + 1) =
          c * ((((τ : ℝ) + q) / q) ^ (D + 1) / F) / ((τ : ℝ) ^ (D + 1) / F) := by
        rw [show (1 : ℝ) + q / τ = (τ + q) / τ by field_simp]
        simp only [div_pow]
        field_simp
      show smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLatNm y A.a) τ / ((τ : ℝ) ^ (D + 1) / F) ≤ _
      rw [e, div_le_div_iff_of_pos_right (by positivity)]
      calc _ ≤ c * ((((τ / q + 1 : ℕ) : ℝ)) ^ (D + 1) / F) := h1
        _ ≤ c * ((((τ : ℝ) + q) / q) ^ (D + 1) / F) := by gcongr
    have hlim : Tendsto (fun τ : ℕ => c / (q : ℝ) ^ (D + 1) * (1 + q / (τ : ℝ)) ^ (D + 1)) atTop
        (𝓝 (c / (q : ℝ) ^ (D + 1))) := by
      have h0 : Tendsto (fun τ : ℕ => (q : ℝ) / τ) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow (D + 1) |>.const_mul (c / (q : ℝ) ^ (D + 1))
    calc limsup f atTop ≤ limsup (fun τ : ℕ => c / (q : ℝ) ^ (D + 1) * (1 + q / (τ : ℝ)) ^ (D + 1)) atTop :=
          limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop hf0) hlim.isBoundedUnder_le
      _ = c / (q : ℝ) ^ (D + 1) := hlim.limsup_eq

  have hT := tendsto_fam_zcomb (hII K ι) hY hsemi.1 (show IsSmoothHerm (fsH ι) from
    GroundTheory.Heights₂.Heights.Inter.isSmoothHerm_ofMetrics_fs 1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ q : ℕ in atTop, limsup f atTop - ε ≤
      II K ι (mCoordIdeal y) (D + 1) (fun _ => HermLine.zcomb A (fsH ι) q 1) / (q : ℝ) ^ (D + 1) := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hk := key q hq ε hε
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (D + 1) := one_le_pow₀ (by exact_mod_cast hq)
    have hεq : ε / (q : ℝ) ^ (D + 1) ≤ ε := div_le_self hε.le hq1
    rw [add_div] at hk
    linarith
  have := ge_of_tendsto hT hev
  linarith
end
end GroundTheory.Heights₂.Heights.ForSecondHalf
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ProvParts
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
theorem hs_iff (hHS : MoriwakiHSStatement) (hBig : MoriwakiBigStatement) (hP : PackingStatement) :
    Prov.HS ↔ ArithmeticHilbertSamuelUpperBoundNumberField ∧ HilbertSamuel.G3.Statement ∧ HilbertSamuel.ArithmeticVolumeMultiplicative.Statement := by
  obtain ⟨g1, z1, z2, g6p, -, -⟩ := Giv.hsLinks_of_moriwaki hHS hBig
  exact ⟨fun h => h.2.2.2.2.2.2, fun h =>
    ⟨z1, z2, g1, g6p, ForSecondHalf.G6ppB.of_moriwaki hBig hHS, ForSecondHalf.NefBundleMoriwaki.of_moriwaki hHS hP, h⟩⟩
end GlobalTheory.CompanionTheory.Ar.ProvParts
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ProvParts
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
theorem solution (hHS : MoriwakiHSStatement) (hBig : MoriwakiBigStatement) (hP : PackingStatement) :
    Prov.All ↔ (ArithmeticHilbertSamuelUpperBoundNumberField ∧ HilbertSamuel.G3.Statement ∧ HilbertSamuel.ArithmeticVolumeMultiplicative.Statement) ∧
      (ReciprocityTheory.AnForm.P.UnifIntStatement ∧ ReciprocityTheory.AnForm.P.RegGlobalStatement) ∧
        (PushDown.Statement ∧ GrassmannianHeightZTwo.Statement) ∧ SlopeBoundSt := by
  rw [Prov.All, hs_iff hHS hBig hP, an_iff, nineFree_iff hHS hBig]
