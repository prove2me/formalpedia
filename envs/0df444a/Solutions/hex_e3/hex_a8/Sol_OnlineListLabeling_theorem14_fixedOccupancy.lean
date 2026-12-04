-- Prove2me | solution 1 for OnlineListLabeling.theorem14_fixedOccupancy
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T23:48:34.195497+00:00
-- url     : https://prove2.me/submissions/0dc7688f-632d-4fc8-992e-8ffd02aa70c9

import Theorems.hex_01.hex_91.Thm_OnlineListLabeling_fixedAmbientCharge
import Theorems.hex_c5.hex_93.Thm_OnlineListLabeling_fixedShiftBridge
import Theorems.hex_87.hex_50.Thm_OnlineListLabeling_lemma6_levelInverseMargin

open OnlineListLabeling

private theorem ceilingCapacity (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (1 + ε) * (denseCeiling m ε : ℝ) ≤ m := by
  have hfloor : (denseCeiling m ε : ℝ) ≤ (m : ℝ) / (1 + ε) := Nat.floor_le (by positivity)
  simpa only [mul_comm] using (le_div_iff₀ (show 0 < 1 + ε by positivity)).1 hfloor

private theorem shiftedCapacity (m d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hd : (1 + ε) * (d : ℝ) ≤ m) :
    (1 + ε / (2 + ε)) * ((m + d : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
  have hden : 0 < 2 + ε := by linarith
  apply (mul_le_mul_iff_right₀ hden).mp
  push_cast
  have hidentity : (1 + ε / (2 + ε)) * (2 + ε) = 2 * (1 + ε) := by
    field_simp
    ring
  calc
    (2 + ε) * ((1 + ε / (2 + ε)) * ((m : ℝ) + d)) =
        (2 * (1 + ε)) * (m + d) := by
      rw [← hidentity]
      ring
    _ ≤ (2 + ε) * (2 * (m : ℝ)) := by nlinarith only [hd]

private theorem logOneLe {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logCost n := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h

private theorem logThreeHalvesDouble {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K)
    (hdouble : K ≤ 2 * m) : logThreeHalves K ≤ 4 * logThreeHalves m := by
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlog := Real.logb_le_logb_of_le hbase hKpos
    (show (K : ℝ) ≤ 2 * m by exact_mod_cast hdouble)
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hmpos.ne', Real.logb_self_eq_one hbase] at hlog
  have hlogBound : logCost K ≤ 2 * logCost m := by
    change logCost K ≤ 1 + logCost m at hlog
    linarith [logOneLe hm]
  have hmnonneg : 0 ≤ logCost m := by linarith [logOneLe hm]
  have hKnonneg : 0 ≤ logCost K := by linarith [logOneLe hK]
  have hsqrt : Real.sqrt (logCost K) ≤ 2 * Real.sqrt (logCost m) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hmnonneg]
    linarith
  calc
    logThreeHalves K ≤ (2 * logCost m) * (2 * Real.sqrt (logCost m)) :=
      mul_le_mul hlogBound hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * logThreeHalves m := by unfold logThreeHalves; ring

private theorem insertCostLe {m d n : ℕ} (A : HistoryIndependent m d)
    (h : n + 1 ≤ d) (r : Fin (n + 1)) : A.insertCost h r ≤ (n + 1 : ℕ) := by
  classical
  let p := (A.insertion n h r).joint
  have hsum : (∑ a, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have htotal : ∑ a, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hsum, ENNReal.toReal_one]
  change expectation p _ ≤ _
  unfold expectation
  calc
    _ ≤ ∑ a, (p a).toReal * ((n + 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      change (editCost r a.1.slots a.2.slots : ℝ) ≤ _
      apply Nat.cast_le.mpr
      unfold editCost
      exact (Nat.add_le_add_left ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) 1).trans_eq
        (Nat.add_comm 1 n)
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => fixedShiftZenoLaw m (denseCeiling m ε) n (ε / (2 + ε)) r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)),
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m := by
  obtain ⟨B, hB, charge⟩ := fixedAmbientCharge
  obtain ⟨D, hD, threshold, _, marginBound⟩ := lemma6_levelInverseMargin
  let cutoff : ℕ := max 32 threshold
  let C : ℝ := (cutoff : ℝ) + 10 + 48 * B * D
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m ε hε hε₁
  let d := denseCeiling m ε
  let K := m + d
  let η := ε / (2 + ε)
  have hdCap : (1 + ε) * (d : ℝ) ≤ m := ceilingCapacity m ε hε
  have hd : d ≤ m := by
    exact_mod_cast (show (d : ℝ) ≤ m by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg d)])
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := (div_lt_iff₀ (by linarith : 0 < 2 + ε)).2 (by linarith)
  have hcap : (1 + η) * (K : ℝ) ≤ ((2 * m : ℕ) : ℝ) := shiftedCapacity m d ε hε hdCap
  obtain ⟨A, hsym, hlaw, bridge⟩ := fixedShiftBridge m d η hd hη hη₁ hcap
  refine ⟨A, hsym, hlaw, ?_⟩
  intro n h r
  have hnm : n + 1 ≤ m := h.trans hd
  have hm : 2 ≤ m := by
    by_contra! hm
    have hm1 : m = 1 := by omega
    have hd1 : d = 1 := by omega
    rw [hd1, hm1] at hdCap
    norm_num at hdCap
    linarith
  have hmK : m ≤ K := Nat.le_add_right _ _
  have hK2 : 2 ≤ K := hm.trans hmK
  have hlogm : 1 ≤ logThreeHalves m := by
    have hlog := logOneLe hm
    have hroot : 1 ≤ Real.sqrt (logCost m) := by simpa using Real.sqrt_le_sqrt hlog
    unfold logThreeHalves
    nlinarith [mul_nonneg (sub_nonneg.2 hlog) (sub_nonneg.2 hroot)]
  have hunit : 1 ≤ logThreeHalves m / ε := (le_div_iff₀ hε).2 (by linarith)
  have hnormalizer : C / ε * logThreeHalves m = C * (logThreeHalves m / ε) := by ring
  have hboth (hInsert : A.insertCost h r ≤ C / ε * logThreeHalves m) :
      A.insertCost h r ≤ C / ε * logThreeHalves m ∧
        A.deleteCost h r ≤ C / ε * logThreeHalves m := by
    refine ⟨hInsert, ?_⟩
    unfold HistoryIndependent.deleteCost HistoryIndependent.insertCost at *
    rw [← hsym n h r]
    exact hInsert
  apply hboth
  have htrivial : A.insertCost h r ≤ (m : ℝ) := (insertCostLe A h r).trans (by exact_mod_cast hnm)
  by_cases hsize : cutoff ≤ K
  · by_cases hslack : 2 < η * (K : ℝ)
    · have hsucc : K - 1 + 1 = K := by omega
      have hlevels : ∀ (p : Priority) (i : ℕ),
          (((zenoTree (2 * m) K η p).levelNodes i).map
            fun s => (s.slack K η)⁻¹).sum / (2 : ℝ) ^ i ≤ D / η :=
        fun p i => marginBound (2 * m) K η p ((le_max_right 32 threshold).trans hsize) hη hη₁ hcap i
      have hmean := charge (2 * m) (K - 1) η (D / η)
        (by rw [hsucc]; exact (le_max_left 32 threshold).trans hsize) hη hη₁
        (by rw [hsucc]; exact hslack) (by rw [hsucc]; exact hcap) (by positivity)
        (by simpa only [hsucc] using hlevels)
      have hmean' := hmean.trans_eq (congrArg (fun u => 1 + B * (D / η) * logThreeHalves u) hsucc)
      have hfrac : D / η ≤ 3 * D / ε := by
        change D / (ε / (2 + ε)) ≤ 3 * D / ε
        rw [div_div_eq_mul_div]
        exact (div_le_div_iff_of_pos_right hε).2 (by nlinarith [mul_nonneg hD.le (sub_nonneg.2 hε₁.le)])
      have hlogK : 0 ≤ logThreeHalves K :=
        mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (logOneLe hK2)) (Real.sqrt_nonneg _)
      have hlogCompare := logThreeHalvesDouble hm hK2 (show K ≤ 2 * m by dsimp [K]; omega)
      have hprod : (D / η) * logThreeHalves K ≤
          (3 * D / ε) * (4 * logThreeHalves m) := by
        exact mul_le_mul hfrac hlogCompare hlogK (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * B by positivity)
      have hconst : (4 + 48 * B * D) ≤ C := by
        dsimp [C]
        linarith only [show (0 : ℝ) ≤ cutoff by positivity]
      calc
        A.insertCost h r ≤ 4 * mean (fixedAmbientEditCost (2 * m) (K - 1) η) := bridge n h r
        _ ≤ 4 * (1 + B * (D / η) * logThreeHalves K) :=
          mul_le_mul_of_nonneg_left hmean' (by norm_num)
        _ ≤ (4 + 48 * B * D) * (logThreeHalves m / ε) := by
          linarith only [hmul, mul_le_mul_of_nonneg_left hunit (by norm_num : (0 : ℝ) ≤ 4),
            show 4 * B * ((3 * D / ε) * (4 * logThreeHalves m)) =
              48 * B * D * (logThreeHalves m / ε) by ring]
        _ ≤ _ := by rw [hnormalizer]; exact mul_le_mul_of_nonneg_right hconst (by linarith)
    · have hsmall : ε * (m : ℝ) ≤ 6 := by
        have hslack' : η * (K : ℝ) ≤ 2 := le_of_not_gt hslack
        have hηeq : η * (2 + ε) = ε := by dsimp [η]; field_simp
        have hmK' : (m : ℝ) ≤ K := by exact_mod_cast hmK
        calc
          ε * (m : ℝ) ≤ ε * (K : ℝ) := mul_le_mul_of_nonneg_left hmK' hε.le
          _ = (η * (2 + ε)) * (K : ℝ) := by rw [hηeq]
          _ = (η * (K : ℝ)) * (2 + ε) := by ring
          _ ≤ 2 * (2 + ε) := mul_le_mul_of_nonneg_right hslack' (by positivity)
          _ ≤ 6 := by linarith
      have hsmallC : (6 : ℝ) ≤ C := by
        dsimp [C]
        nlinarith [show (0 : ℝ) ≤ cutoff by positivity, mul_nonneg hB.le hD.le]
      calc
        A.insertCost h r ≤ (m : ℝ) := htrivial
        _ ≤ 6 / ε := (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hsmall)
        _ ≤ C / ε := div_le_div_of_nonneg_right hsmallC hε.le
        _ ≤ _ := le_mul_of_one_le_right (by dsimp [C]; positivity) hlogm
  · have hcapM : (m : ℝ) ≤ cutoff := by exact_mod_cast hmK.trans (le_of_not_ge hsize)
    have hcutC : (cutoff : ℝ) ≤ C := by dsimp [C]; nlinarith [mul_nonneg hB.le hD.le]
    exact htrivial.trans (hcapM.trans (by
      rw [hnormalizer]
      exact hcutC.trans (le_mul_of_one_le_right (by dsimp [C]; positivity) hunit)))
