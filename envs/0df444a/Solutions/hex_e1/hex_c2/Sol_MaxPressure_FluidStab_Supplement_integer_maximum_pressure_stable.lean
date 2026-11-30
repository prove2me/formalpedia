-- Prove2me | solution 1 for MaxPressure.FluidStab.Supplement.integer_maximum_pressure_stable
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:11.387242+00:00
-- url     : https://prove2.me/submissions/6836ea0a-b3af-4da6-8ce0-69b3203ac6c1

import Mathlib
import Definitions.hex_85.hex_f5.Def_MaxPressure_FluidStab_Supplement_Histories

open MaxPressure
open MaxPressure.FluidStab
open MaxPressure.FluidStab.Supplement

open MeasureTheory Filter Topology

theorem solution
    {I J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : FluidStab.Network I J K) (P : Throughput.Primitives I J Ω)
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : Policy I J Ω)
    (hN : N.Standing) (hP : P.Valid (throughputNetwork N) Pr)
    (hEAA : IntegerEAA N) (hSAP : SAPFeasible N)
    (hlegal : Admissible N P Pr p false)
    (hMP : MaximumPressurePolicy N Pr p (integerAllocs N) false) :
    Stable N Pr p false := by
      intro s hs
      obtain ⟨_, hLH⟩ := hlegal s hs
      have hMPs := hMP s hs
      have hGood := hP.2.2.2.2.2.2.2.2
      unfold Throughput.PathwiseStable
      filter_upwards [hLH, hMPs, hGood] with ω hL hM hG
      obtain ⟨hsL, hfin, hepi, hres0, hstartdec, hfinT, hTV, hTlt, hTint, halloc, hpos, -, hZB,
        -, hZeq, -, -, -, -, -, h0dec, hdecfin, hfindec, hconst⟩ := hL
      set h := p s ω with hh
      -- basic facts on the network
      have hBnn : ∀ j i, 0 ≤ N.B j i := fun j i => by rcases hN.2.1 j i with h | h <;> simp [h]
      have hBle : ∀ j i, N.B j i ≤ 1 := fun j i => by rcases hN.2.1 j i with h | h <;> simp [h]
      have hAnn : ∀ k j, 0 ≤ N.A k j := fun k j => by rcases hN.1 k j with h | h <;> simp [h]
      have halloc01 : ∀ a ∈ allocSet N, ∀ j, 0 ≤ a j ∧ a j ≤ 1 := by
        intro a ha j
        refine ⟨ha.1 j, ?_⟩
        obtain ⟨k, hk⟩ := hN.2.2.2.2.1 j
        have h1 := ha.2.1 k
        have : N.A k j * a j ≤ ∑ j', N.A k j' * a j' :=
          Finset.single_le_sum (f := fun j' => N.A k j' * a j') (fun j' _ => mul_nonneg (hAnn k j') (ha.1 j')) (Finset.mem_univ j)
        rw [hk] at this; linarith
      set G : ℝ := ∑ i : Fin I, ∑ j : Fin J, |R N i j| with hG_def
      have hRa : ∀ a : Fin J → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → ∀ i, |(Matrix.mulVec (R N) (a)) i| ≤ G := by
        intro a ha i
        have h1 : |(Matrix.mulVec (R N) a) i| ≤ ∑ j, |R N i j| := by
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have := ha j
          calc |R N i j| * |a j| ≤ |R N i j| * 1 := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); rw [abs_of_nonneg this.1]; exact this.2
            _ = _ := mul_one _
        exact h1.trans (Finset.single_le_sum (f := fun i => ∑ j, |R N i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
      have hZnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ h.Z t i := fun t ht => (hZB t ht).1
      -- pressure bound at decisions
      have hpress : ∃ D, ∀ u ∈ h.decisions, 0 ≤ u → -D ≤ pressure N (h.rate u) (h.Z u) := by
        obtain ⟨F, π, hF, hπ0, hπ1, hRx⟩ := hSAP
        refine ⟨2 * ((J:ℝ) * ∑ _i : Fin I, G), fun u hu hu0 => ?_⟩
        set z := h.Z u with hz
        set z' : Fin I → ℝ := fun i => if (J:ℝ) ≤ z i then z i else 0 with hz'
        have hz'nn : ∀ i, 0 ≤ z' i := by
          intro i; simp only [hz']; split_ifs
          · exact hZnn u hu0 i
          · exact le_rfl
        obtain ⟨a, haI, hamax, hacon⟩ := hEAA z' hz'nn
        have hfeas : a ∈ physicallyFeasible N (snapshot s h u) false := by
          refine ⟨haI.1, by simp, ?_⟩
          intro i
          show (∑ j : Fin J, if 0 < a j ∧ j ∉ before s h u then N.B j i.succ else 0) ≤
            h.Z u i - ∑ j ∈ before s h u, N.B j i.succ
          have hbef := (hZB u hu0).2 i
          by_cases hex : ∃ j, 0 < a j ∧ N.B j i.succ = 1
          · obtain ⟨j0, hj0a, hj0B⟩ := hex
            have hcon : i ∈ constituentBuffers N a := by
              show 0 < ∑ j, a j * N.B j i.succ
              have hle : a j0 * N.B j0 i.succ ≤ ∑ j, a j * N.B j i.succ :=
                Finset.single_le_sum (f := fun j => a j * N.B j i.succ)
                  (fun j _ => mul_nonneg (haI.1.1 j) (hBnn j _)) (Finset.mem_univ j0)
              rw [hj0B, mul_one] at hle; linarith
            have hzi := hacon i hcon
            have hJz : (J:ℝ) ≤ z i := by
              by_contra hc
              simp only [hz', if_neg hc] at hzi
              exact lt_irrefl _ hzi
            have h1 : (∑ j : Fin J, if 0 < a j ∧ j ∉ before s h u then N.B j i.succ else 0) ≤
                ∑ j : Fin J, if j ∈ before s h u then 0 else N.B j i.succ := by
              apply Finset.sum_le_sum; intro j _
              split_ifs <;> first | exact le_rfl | exact hBnn _ _ | (exfalso; tauto)
            have h2 : (∑ j ∈ before s h u, N.B j i.succ) =
                ∑ j : Fin J, if j ∈ before s h u then N.B j i.succ else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            have h3 : (∑ j : Fin J, if j ∈ before s h u then 0 else N.B j i.succ) +
                (∑ j : Fin J, if j ∈ before s h u then N.B j i.succ else 0) =
                ∑ j : Fin J, N.B j i.succ := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
            have h4 : (∑ j : Fin J, N.B j i.succ) ≤ J := by
              have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
                (fun j _ => hBle j i.succ)
              simpa using this
            have : z i = h.Z u i := rfl
            linarith
          · push_neg at hex
            have h0 : (∑ j : Fin J, if 0 < a j ∧ j ∉ before s h u then N.B j i.succ else 0) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              split_ifs with hc
              · rcases hN.2.1 j i.succ with hb | hb
                · exact hb
                · exact absurd hb (hex j hc.1)
              · rfl
            rw [h0]; linarith
        obtain ⟨_, hmax⟩ := hM u hu
        have h1 := hmax a ⟨haI, hfeas⟩
        have hdiff : ∀ b ∈ integerAllocs N,
            |pressure N b z - pressure N b z'| ≤ (J:ℝ) * ∑ _i : Fin I, G := by
          intro b hb
          have hb01 := halloc01 b hb.1
          have heq : pressure N b z - pressure N b z' =
              ∑ i, (z i - z' i) * (Matrix.mulVec (R N) b) i := by
            simp only [pressure, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
          rw [heq, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          have hzz : |z i - z' i| ≤ J := by
            simp only [hz']
            split_ifs with hc
            · simp
            · rw [sub_zero, abs_of_nonneg (hZnn u hu0 i)]; push_neg at hc; exact hc.le
          exact mul_le_mul hzz (hRa b hb01 i) (abs_nonneg _) (Nat.cast_nonneg _)
        have havg : ∑ b ∈ F, π b * pressure N b z = 0 := by
          have : ∑ b ∈ F, π b * pressure N b z =
              z ⬝ᵥ (Matrix.mulVec (R N) (fun j => ∑ a ∈ F, a j * π a)) := by
            simp only [pressure, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro b _
            ring
          rw [this, hRx]; simp
        have hbF : ∀ b ∈ F, pressure N b z ≤ pressure N (h.rate u) z + 2 * ((J:ℝ) * ∑ _i : Fin I, G) := by
          intro b hbF
          have hbI : b ∈ integerAllocs N := by rw [← hF]; exact hbF
          have e1 := abs_le.mp (hdiff b hbI)
          have e2 := abs_le.mp (hdiff a haI)
          have e3 := hamax b hbI
          linarith
        have : ∑ b ∈ F, π b * pressure N b z ≤
            ∑ b ∈ F, π b * (pressure N (h.rate u) z + 2 * ((J:ℝ) * ∑ _i : Fin I, G)) :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hbF b hb) (hπ0 b hb)
        rw [← Finset.sum_mul, hπ1, one_mul, havg] at this
        linarith
      obtain ⟨D, hD⟩ := hpress
      -- last decision
      have hlast : ∀ t, 0 ≤ t → ∃ u ∈ h.decisions, 0 ≤ u ∧ u ≤ t ∧ h.rate t = h.rate u ∧ h.Z t = h.Z u := by
        intro t ht
        have hSfin : (h.decisions ∩ Set.Icc 0 t).Finite := hdecfin t ht
        have h0S : (0:ℝ) ∈ hSfin.toFinset := by simp [h0dec, ht]
        set u := hSfin.toFinset.max' ⟨0, h0S⟩ with hu
        have huS : u ∈ hSfin.toFinset := Finset.max'_mem _ _
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc] at huS
        have hmax : ∀ d ∈ h.decisions, 0 ≤ d → d ≤ t → d ≤ u := fun d hd hd0 hdt =>
          Finset.le_max' _ _ (by simp [hd, hd0, hdt])
        refine ⟨u, huS.1, huS.2.1, huS.2.2, ?_, ?_⟩
        · rcases eq_or_lt_of_le huS.2.2 with heq | hlt
          · rw [heq]
          · have hF : (h.decisions ∩ Set.Ioc t (t+1)).Finite :=
              (hdecfin (t+1) (by linarith)).subset (fun d hd => ⟨hd.1, by linarith [hd.2.1], hd.2.2⟩)
            have hnot : t ∉ h.decisions ∩ Set.Ioc t (t+1) := fun hh => lt_irrefl t hh.2.1
            have hopen : (h.decisions ∩ Set.Ioc t (t+1))ᶜ ∈ 𝓝 t :=
              hF.isClosed.isOpen_compl.mem_nhds hnot
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
            have hv : t < t + min ε 1 := by have := lt_min hε one_pos; linarith
            have := hconst u (t + min ε 1) huS.2.1 (by linarith) ?_ t ⟨huS.2.2, hv⟩
            · exact this
            · ext d
              simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
              intro ⟨hud, hdv⟩ hd
              by_cases hdt : d ≤ t
              · have := hmax d hd (by linarith) hdt; linarith
              · push_neg at hdt
                apply hball (show d ∈ Metric.ball t ε from ?_) ⟨hd, hdt, by linarith [min_le_right ε 1]⟩
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
                linarith [min_le_left ε 1]
        · funext i
          have hf : ∀ j, finished h j t = finished h j u := by
            intro j
            unfold finished
            congr 1
            ext n
            simp only [Set.mem_setOf_eq]
            constructor
            · rintro ⟨hn, hft⟩
              refine ⟨hn, ?_⟩
              have hne : h.finish j n ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hft
              obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
              rw [← hv] at hft ⊢
              have hvt : v ≤ t := WithTop.coe_le_coe.mp hft
              have hv0 : 0 ≤ v := by
                have := (hepi j n hn); have h2 := this.1.trans this.2.1; rw [← hv] at h2
                exact WithTop.coe_le_coe.mp (by simpa using h2)
              exact WithTop.coe_le_coe.mpr (hmax v (hfindec j n v hn hv.symm) hv0 hvt)
            · rintro ⟨hn, hfu⟩
              exact ⟨hn, hfu.trans (WithTop.coe_le_coe.mpr huS.2.2)⟩
          rw [hZeq t i ht, hZeq u i huS.2.1]
          simp only [hf]
      have hpress' : ∀ t, 0 ≤ t → -D ≤ pressure N (h.rate t) (h.Z t) := by
        intro t ht
        obtain ⟨u, hu, hu0, hut, hr, hz⟩ := hlast t ht
        rw [hr, hz]; exact hD u hu hu0
      set W : ℝ → Fin I → ℝ := fun t i => (s.queue i : ℝ) - (Matrix.mulVec (R N) (h.T t)) i with hW
      have herr : ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → ∀ i, |h.Z t i - W t i| ≤ ε * t + K := by
        have hP0 : ∀ j i i' ω, P.Phi j i i' 0 ω = 0 := hP.2.2.2.2.2.2.1
        have hrate : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.rate t j ∧ h.rate t j ≤ 1 :=
          fun t ht j => halloc01 _ (halloc t ht) j
        have gen : ∀ (g : ℕ → ℝ) (c : ℝ), Tendsto (fun n : ℕ => g n / n) atTop (𝓝 c) →
            ∀ ε > 0, ∃ K, ∀ n : ℕ, |g n - c * n| ≤ ε * n + K := by
          intro g c hg ε hε
          obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hg) ε hε
          refine ⟨∑ k ∈ Finset.range (N0 + 1), |g k - c * k|, fun n => ?_⟩
          have hK0 : 0 ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          by_cases hn : n ≤ N0
          · have : |g n - c * n| ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
              Finset.single_le_sum (f := fun k => |g k - c * k|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.2 (by omega))
            have : (0:ℝ) ≤ ε * n := by positivity
            linarith
          · have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have h1 := hN0 n (by omega)
            rw [Real.dist_eq] at h1
            have : g n - c * n = n * (g n / n - c) := by field_simp
            rw [this, abs_mul, abs_of_pos hnpos]
            have := mul_le_mul_of_nonneg_left h1.le hnpos.le
            linarith
        have hV : ∀ j, ∀ ε > 0, ∃ K, ∀ n : ℕ,
            |BellWilliams2001.ThresholdPolicy.partialSum (fun l => (delayedPrimitives N P s).eta j l ω) n
              - N.m j * n| ≤ ε * n + K := by
          intro j ε hε
          obtain ⟨K, hK⟩ := gen _ (N.m j) (hG.1 j) ε hε
          have hK0 : 0 ≤ K := by
            have := hK 0; simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add] at this
            exact (abs_nonneg _).trans this
          cases hr : s.residual j with
          | none =>
            refine ⟨K, fun n => ?_⟩
            have : (fun l => (delayedPrimitives N P s).eta j l ω) = fun l => P.eta j l ω := by
              funext l; simp [delayedPrimitives, hr]
            rw [this]; exact hK n
          | some r =>
            have hsum : ∀ n, BellWilliams2001.ThresholdPolicy.partialSum
                (fun l => (delayedPrimitives N P s).eta j l ω) (n+1) =
                r + BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) n := by
              intro n
              induction n with
              | zero => simp [BellWilliams2001.ThresholdPolicy.partialSum, delayedPrimitives, hr]
              | succ n ih =>
                simp only [BellWilliams2001.ThresholdPolicy.partialSum] at ih ⊢
                rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1), ih,
                  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
                simp [delayedPrimitives, hr]; ring
            refine ⟨K + |r| + |N.m j|, fun n => ?_⟩
            rcases n with _ | n
            · simp [BellWilliams2001.ThresholdPolicy.partialSum]; positivity
            · rw [hsum]
              have h1 := abs_le.1 (hK n)
              have := le_abs_self r; have := neg_abs_le r
              have := le_abs_self (N.m j); have := neg_abs_le (N.m j)
              push_cast
              rw [abs_le]; constructor <;> linarith
        have hPhi : ∀ j i i', ∀ ε > 0, ∃ K, ∀ n : ℕ,
            |((delayedPrimitives N P s).Phi j i i' n ω : ℝ) - N.P j i i' * n| ≤ ε * n + K := by
          intro j i i' ε hε
          obtain ⟨K, hK⟩ := gen _ (N.P j i i') (hG.2 j i i') ε hε
          have hK0 : 0 ≤ K := by
            have := hK 0; simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add] at this
            exact (abs_nonneg _).trans this
          cases hr : s.residual j with
          | none =>
            refine ⟨K, fun n => ?_⟩
            simpa [delayedPrimitives, hr] using hK n
          | some r =>
            refine ⟨K + 1 + |N.P j i i'|, fun n => ?_⟩
            rcases n with _ | n
            · simp [delayedPrimitives, hr]; positivity
            · have e : ((delayedPrimitives N P s).Phi j i i' (n+1) ω : ℝ) =
                  ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) + (P.Phi j i i' n ω : ℝ) := by
                simp [delayedPrimitives, hr]
              have hind : ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
                split_ifs <;> simp
              have hind0 : (0:ℝ) ≤ ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) := by
                positivity
              rw [e]
              have h1 := abs_le.1 (hK n)
              have := le_abs_self (N.P j i i'); have := neg_abs_le (N.P j i i')
              push_cast at hind hind0 ⊢
              rw [abs_le]; constructor <;> linarith
        have hPhi0 : ∀ j i i', (delayedPrimitives N P s).Phi j i i' 0 ω = 0 := by
          intro j i i'
          cases hr : s.residual j <;> simp [delayedPrimitives, hr, hP0]
        have hT : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.T t j ∧ h.T t j ≤ t := by
          intro t ht j
          obtain ⟨hint, heq⟩ := (hTint j).2.2 t ht
          rw [heq]
          have hii : IntervalIntegrable (fun u => h.rate u j) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 hint
          constructor
          · exact intervalIntegral.integral_nonneg ht (fun u hu => (hrate u hu.1 j).1)
          · have := intervalIntegral.integral_mono_on ht hii intervalIntegrable_const
              (fun u hu => (hrate u hu.1 j).2)
            simpa using this
        have hfb : ∀ j, ∃ K0, 0 ≤ K0 ∧ ∀ t, 0 ≤ t → N.m j * (finished h j t : ℝ) ≤ 2 * t + 2 * K0 := by
          intro j
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0⟩ := hV j (N.m j / 2) (by positivity)
          refine ⟨|K0|, abs_nonneg _, fun t ht => ?_⟩
          have h1 := (hTV j t ht).1
          have h2 := abs_le.1 (hK0 (finished h j t))
          have := (hT t ht j).2
          have := le_abs_self K0
          simp only at h1
          linarith
        have hfT : ∀ j, ∀ δ > 0, ∃ K, ∀ t, 0 ≤ t →
            |(finished h j t : ℝ) - FluidStab.μ N j * h.T t j| ≤ δ * t + K := by
          intro j δ hδ
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0nn, hK0⟩ := hfb j
          obtain ⟨K', hK'⟩ := hV j (δ * N.m j ^ 2 / 2) (by positivity)
          refine ⟨δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1, fun t ht => ?_⟩
          have h1 := hTV j t ht
          simp only at h1
          have a := abs_le.1 (hK' (finished h j t))
          have b := abs_le.1 (hK' (finished h j t + 1))
          push_cast at b
          have hb := hK0 t ht
          set f : ℝ := (finished h j t : ℝ) with hfdef
          have hεf : δ * N.m j ^ 2 / 2 * f ≤ δ * N.m j * t + δ * N.m j * K0 := by
            have : δ * N.m j ^ 2 / 2 * f = δ * N.m j / 2 * (N.m j * f) := by ring
            rw [this]
            calc δ * N.m j / 2 * (N.m j * f) ≤ δ * N.m j / 2 * (2 * t + 2 * K0) :=
                  mul_le_mul_of_nonneg_left hb (by positivity)
              _ = _ := by ring
          have hK'a := le_abs_self K'
          have key : |N.m j * f - h.T t j| ≤
              N.m j * (δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1) + δ * N.m j * t := by
            have e : N.m j * (δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1) =
                δ * N.m j * K0 + δ * N.m j ^ 2 / 2 + |K'| + N.m j := by field_simp
            have hδm2 : 0 ≤ δ * N.m j ^ 2 := by positivity
            rw [e, abs_le]; constructor <;> linarith
          have e2 : f - FluidStab.μ N j * h.T t j = (N.m j * f - h.T t j) / N.m j := by
            unfold FluidStab.μ; field_simp
          rw [e2, abs_div, abs_of_pos hm, div_le_iff₀ hm]
          linarith
        have hPT : ∀ j a b, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t →
            |((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) -
              N.P j a b * (FluidStab.μ N j * h.T t j)| ≤ ε * t + K := by
          intro j a b ε hε
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0nn, hK0⟩ := hfb j
          obtain ⟨K1, hK1⟩ := hPhi j a b (ε * N.m j / 4) (by positivity)
          obtain ⟨K2, hK2⟩ := hfT j (ε / (2 * (|N.P j a b| + 1))) (by positivity)
          refine ⟨ε * K0 / 2 + |K1| + |N.P j a b| * |K2|, fun t ht => ?_⟩
          have h1 := hK1 (finished h j t)
          have h2 := hK2 t ht
          have hb := hK0 t ht
          set f : ℝ := (finished h j t : ℝ) with hfdef
          have hεf : ε * N.m j / 4 * f ≤ ε * t / 2 + ε * K0 / 2 := by
            have : ε * N.m j / 4 * f = ε / 4 * (N.m j * f) := by ring
            rw [this]; have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ε/4); linarith
          have hP2 : |N.P j a b| * (ε / (2 * (|N.P j a b| + 1))) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [abs_nonneg (N.P j a b)]
          have hP3 : |N.P j a b| * (ε / (2 * (|N.P j a b| + 1))) * t ≤ ε / 2 * t :=
            mul_le_mul_of_nonneg_right hP2 ht
          have hP4 : |N.P j a b| * K2 ≤ |N.P j a b| * |K2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
          have hK1a := le_abs_self K1
          calc _ = |(((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) - N.P j a b * f) +
                  N.P j a b * (f - FluidStab.μ N j * h.T t j)| := by ring_nf
            _ ≤ |((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) - N.P j a b * f| +
                  |N.P j a b| * |f - FluidStab.μ N j * h.T t j| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ (ε * N.m j / 4 * f + K1) +
                  |N.P j a b| * ((ε / (2 * (|N.P j a b| + 1))) * t + K2) :=
                add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
            _ ≤ _ := by linarith
        have hsumS : ∀ {α : Type} [DecidableEq α] (S : Finset α) (e : α → ℝ → ℝ),
            (∀ x ∈ S, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e x t| ≤ ε * t + K) →
            ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |∑ x ∈ S, e x t| ≤ ε * t + K := by
          intro α _ S e
          induction S using Finset.induction_on with
          | empty => intro _ ε hε; exact ⟨0, fun t ht => by simp; positivity⟩
          | insert a S ha ih =>
            intro hx ε hε
            obtain ⟨K1, hK1⟩ := hx a (Finset.mem_insert_self _ _) (ε/2) (by positivity)
            obtain ⟨K2, hK2⟩ := ih (fun x hxS => hx x (Finset.mem_insert_of_mem hxS)) (ε/2) (by positivity)
            refine ⟨K1 + K2, fun t ht => ?_⟩
            rw [Finset.sum_insert ha]
            have := abs_add_le (e a t) (∑ x ∈ S, e x t)
            have := hK1 t ht; have := hK2 t ht
            linarith
        have hsub : ∀ (e1 e2 : ℝ → ℝ),
            (∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e1 t| ≤ ε * t + K) →
            (∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e2 t| ≤ ε * t + K) →
            ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e1 t - e2 t| ≤ ε * t + K := by
          intro e1 e2 h1 h2 ε hε
          obtain ⟨K1, hK1⟩ := h1 (ε/2) (by positivity)
          obtain ⟨K2, hK2⟩ := h2 (ε/2) (by positivity)
          refine ⟨K1 + K2, fun t ht => ?_⟩
          have := abs_sub (e1 t) (e2 t)
          have := hK1 t ht; have := hK2 t ht
          linarith
        have hi : ∀ i : Fin I, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |h.Z t i - W t i| ≤ ε * t + K := by
          intro i
          have hsm : ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |(∑ j, ((∑ i', ((((delayedPrimitives N P s).Phi j i' i.succ
              (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℕ) : ℝ) -
                FluidStab.μ N j * N.B j i' * N.P j i' i.succ * h.T t j)) -
                N.B j i.succ * ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j)))| ≤ ε * t + K := by
            apply hsumS
            intro j _
            apply hsub
            · apply hsumS
              intro i' _ ε hε
              rcases hN.2.1 j i' with hB | hB
              · refine ⟨0, fun t ht => ?_⟩
                have : ¬ (N.B j i' = 1) := by rw [hB]; norm_num
                simp [hB, hPhi0]; positivity
              · obtain ⟨K, hK⟩ := hPT j i' i.succ ε hε
                refine ⟨K, fun t ht => ?_⟩
                have := hK t ht
                simp only [hB, if_true, mul_one]
                convert this using 2; ring
            · intro ε hε
              obtain ⟨K, hK⟩ := hfT j ε hε
              refine ⟨K, fun t ht => ?_⟩
              rcases hN.2.1 j i.succ with hB | hB
              · rw [hB]; simp; linarith [abs_nonneg ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j), hK t ht]
              · rw [hB, one_mul]; exact hK t ht
          intro ε hε
          obtain ⟨K, hK⟩ := hsm ε hε
          refine ⟨K, fun t ht => ?_⟩
          have iden : h.Z t i - W t i = ∑ j, ((∑ i', ((((delayedPrimitives N P s).Phi j i' i.succ
              (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℕ) : ℝ) -
                FluidStab.μ N j * N.B j i' * N.P j i' i.succ * h.T t j)) -
                N.B j i.succ * ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j)) := by
            rw [hZeq t i ht, hW]
            simp only [Matrix.mulVec, dotProduct, R, Finset.sum_sub_distrib, mul_sub, sub_mul,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ (α := Fin (I+1)))]
            ring_nf
            have e1 : ∑ x, (finished h x t : ℝ) * N.B x i.succ = ∑ x, N.B x i.succ * (finished h x t : ℝ) :=
              Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            have e2 : ∑ x, FluidStab.μ N x * N.B x i.succ * h.T t x =
                ∑ x, N.B x i.succ * FluidStab.μ N x * h.T t x :=
              Finset.sum_congr rfl (fun _ _ => by ring)
            rw [e1, e2]; ring
          rw [iden]; exact hK t ht
        intro ε hε
        choose K hK using fun i => hi i ε hε
        refine ⟨∑ i, |K i|, fun t ht i => ?_⟩
        have := hK i t ht
        have : K i ≤ ∑ i, |K i| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        linarith
      have hrate01 : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.rate t j ∧ h.rate t j ≤ 1 :=
        fun t ht j => halloc01 _ (halloc t ht) j
      have hII : ∀ j (a b : ℝ), 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun x => h.rate x j) volume a b := by
        intro j a b ha hb
        have h1 : IntegrableOn (fun x => h.rate x j) (Set.Icc 0 (max a b)) volume := ((hTint j).2.2 _ (le_max_of_le_left ha)).1
        apply IntegrableOn.intervalIntegrable
        apply h1.mono_set
        intro x hx
        rcases Set.mem_uIcc.mp hx with hx | hx
        · exact ⟨le_trans ha hx.1, le_trans hx.2 (le_max_right _ _)⟩
        · exact ⟨le_trans hb hx.1, le_trans hx.2 (le_max_left _ _)⟩
      have hTdiff : ∀ u, 0 ≤ u → ∀ v, u ≤ v → ∀ j, h.T v j - h.T u j = ∫ x in u..v, h.rate x j := by
        intro u hu v huv j
        rw [((hTint j).2.2 v (hu.trans huv)).2, ((hTint j).2.2 u hu).2]
        rw [intervalIntegral.integral_interval_sub_left (hII j 0 v le_rfl (hu.trans huv)) (hII j 0 u le_rfl hu)]
      have hTinc : ∀ u, 0 ≤ u → ∀ j, 0 ≤ h.T (u+1) j - h.T u j ∧ h.T (u+1) j - h.T u j ≤ 1 := by
        intro u hu j
        rw [hTdiff u hu (u+1) (by linarith) j]
        constructor
        · apply intervalIntegral.integral_nonneg (by linarith)
          intro x hx; exact (hrate01 x (hu.trans hx.1) j).1
        · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
            (show u ≤ u + 1 by linarith) (hII j u (u+1) hu (by linarith)) intervalIntegrable_const
            (fun x hx => (hrate01 x (hu.trans hx.1) j).2)
          simpa using this
      have hTinc' : ∀ u, 0 ≤ u → ∀ v, u ≤ v → v ≤ u + 1 → ∀ j, 0 ≤ h.T v j - h.T u j ∧ h.T v j - h.T u j ≤ 1 := by
        intro u hu v huv hv j
        rw [hTdiff u hu v huv j]
        constructor
        · apply intervalIntegral.integral_nonneg huv
          intro x hx; exact (hrate01 x (hu.trans hx.1) j).1
        · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
            huv (hII j u v hu (hu.trans huv)) intervalIntegrable_const
            (fun x hx => (hrate01 x (hu.trans hx.1) j).2)
          simp at this; linarith
      have hWdiff : ∀ u v i, W v i - W u i = -(Matrix.mulVec (R N) (fun j => h.T v j - h.T u j)) i := by
        intro u v i
        simp only [hW, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        ring
      have hWclose : ∀ u, 0 ≤ u → ∀ v, u ≤ v → v ≤ u+1 → ∀ i, |W v i - W u i| ≤ G := by
        intro u hu v huv hv i
        rw [hWdiff u v i, abs_neg]
        exact hRa _ (fun j => hTinc' u hu v huv hv j) i
      have hGnn : 0 ≤ G := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      have hstep : ∀ ε > 0, ∃ K', ∀ u, 0 ≤ u → ∑ i, W (u+1) i ^ 2 ≤ ∑ i, W u i ^ 2 + ε * (u + 1) + K' := by
        intro ε hε
        set c := ε / (2 * ((I:ℝ) * G + 1)) with hc
        have hIG : 0 ≤ (I:ℝ) * G := mul_nonneg (Nat.cast_nonneg _) hGnn
        have hc0 : 0 < c := by positivity
        have hcIG : (I:ℝ) * G * c ≤ ε / 2 := by
          have : c * (2 * ((I:ℝ) * G + 1)) = ε := by rw [hc]; field_simp
          linarith
        obtain ⟨K, hK⟩ := herr c hc0
        refine ⟨2 * (D + (I:ℝ) * G * (G + |K|)) + (I:ℝ) * G^2, fun u hu => ?_⟩
        set a : Fin J → ℝ := fun j => h.T (u+1) j - h.T u j with ha
        have ha01 : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => hTinc u hu j
        set Δ := Matrix.mulVec (R N) a with hΔ
        have hWu1 : ∀ i, W (u+1) i = W u i - Δ i := by
          intro i; have := hWdiff u (u+1) i; rw [hΔ]; linarith
        have hfint : IntervalIntegrable (fun x => ∑ i, W u i * ∑ j, R N i j * h.rate x j) volume u (u+1) := by
          have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin I))
            (f := fun i x => W u i * ∑ j, R N i j * h.rate x j) (fun i _ => by
              apply IntervalIntegrable.const_mul
              have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin J))
                (f := fun j x => R N i j * h.rate x j) (fun j _ => (hII j u (u+1) hu (by linarith)).const_mul _)
              rw [Finset.sum_fn] at this; exact this)
          rw [Finset.sum_fn] at this; exact this
        have hint : ∑ i, W u i * Δ i = ∫ x in u..u+1, ∑ i, W u i * ∑ j, R N i j * h.rate x j := by
          rw [intervalIntegral.integral_finset_sum (fun i _ => ?_)]
          · apply Finset.sum_congr rfl; intro i _
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun j _ => ?_)]
            · congr 1; simp only [hΔ, Matrix.mulVec, dotProduct, ha]; apply Finset.sum_congr rfl; intro j _
              rw [intervalIntegral.integral_const_mul, hTdiff u hu (u+1) (by linarith) j]
            · exact (hII j u (u+1) hu (by linarith)).const_mul _
          · apply IntervalIntegrable.const_mul
            have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin J))
              (f := fun j x => R N i j * h.rate x j) (fun j _ => (hII j u (u+1) hu (by linarith)).const_mul _)
            rw [Finset.sum_fn] at this; exact this
        have hpt : ∀ x ∈ Set.Icc u (u+1), -(D + (I:ℝ) * G * (G + c * (u+1) + |K|)) ≤
            ∑ i, W u i * ∑ j, R N i j * h.rate x j := by
          intro x hx
          have hx0 : 0 ≤ x := hu.trans hx.1
          have hp := hpress' x hx0
          simp only [pressure, dotProduct, Matrix.mulVec] at hp
          have hRr : ∀ i, |∑ j, R N i j * h.rate x j| ≤ G := fun i => by
            have := hRa (h.rate x) (hrate01 x hx0) i; simpa [Matrix.mulVec, dotProduct] using this
          have hterm : ∀ i, -(G * (G + c * (u+1) + |K|)) ≤ (W u i - h.Z x i) * ∑ j, R N i j * h.rate x j := by
            intro i
            have e1 := hWclose u hu x hx.1 hx.2 i
            have e2 := hK x hx0 i
            have e3 : |W u i - h.Z x i| ≤ G + c * (u+1) + |K| := by
              have : |W u i - h.Z x i| ≤ |W x i - W u i| + |h.Z x i - W x i| := by
                rw [abs_sub_comm (W x i)]
                calc |W u i - h.Z x i| = |(W u i - W x i) + (W x i - h.Z x i)| := by ring_nf
                  _ ≤ |W u i - W x i| + |W x i - h.Z x i| := abs_add_le _ _
                  _ = _ := by rw [abs_sub_comm (W x i)]
              have : c * x ≤ c * (u+1) := mul_le_mul_of_nonneg_left hx.2 hc0.le
              have := le_abs_self K
              linarith
            have := abs_mul (W u i - h.Z x i) (∑ j, R N i j * h.rate x j)
            have h4 : |(W u i - h.Z x i) * ∑ j, R N i j * h.rate x j| ≤ (G + c * (u+1) + |K|) * G := by
              rw [this]; exact mul_le_mul e3 (hRr i) (abs_nonneg _) (by have := abs_nonneg K; have := mul_nonneg hc0.le (show (0:ℝ) ≤ u+1 by linarith); linarith)
            have := neg_abs_le ((W u i - h.Z x i) * ∑ j, R N i j * h.rate x j)
            linarith
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hterm i)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hsplit : ∑ i, W u i * ∑ j, R N i j * h.rate x j =
              ∑ i, h.Z x i * ∑ j, R N i j * h.rate x j + ∑ i, (W u i - h.Z x i) * ∑ j, R N i j * h.rate x j := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
          rw [hsplit]
          linarith
        have hlow : -(D + (I:ℝ) * G * (G + c * (u+1) + |K|)) ≤ ∑ i, W u i * Δ i := by
          rw [hint]
          have := intervalIntegral.integral_mono_on (f := fun _ => -(D + (I:ℝ) * G * (G + c * (u+1) + |K|)))
            (g := fun x => ∑ i, W u i * ∑ j, R N i j * h.rate x j) (show u ≤ u + 1 by linarith)
            intervalIntegrable_const hfint hpt
          simpa using this
        have hΔb : ∀ i, Δ i ^ 2 ≤ G ^ 2 := fun i => by
          have := hRa a ha01 i; rw [← hΔ] at this; exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        have h1 : ∑ i, Δ i ^ 2 ≤ ∑ _i : Fin I, G^2 := Finset.sum_le_sum fun i _ => hΔb i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hexp : ∑ i, W (u+1) i ^ 2 = ∑ i, W u i ^ 2 - 2 * ∑ i, W u i * Δ i + ∑ i, Δ i ^ 2 := by
          simp only [hWu1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have h2 : (I:ℝ) * G * (c * (u+1)) ≤ ε / 2 * (u+1) := by
          have := mul_le_mul_of_nonneg_right hcIG (show 0 ≤ u + 1 by linarith)
          rw [← mul_assoc]; exact this
        rw [hexp]
        linarith
      have hWbd : ∀ ε > 0, ∃ K'', ∀ t, 0 ≤ t → ∀ i, |W t i| ≤ ε * t + K'' := by
        intro ε hε
        clear * - hstep hWclose hε
        set e' := ε ^ 2 / 8 with he'
        have he'0 : 0 < e' := by positivity
        obtain ⟨K', hK'⟩ := hstep e' he'0
        set E : ℝ → ℝ := fun t => ∑ i, W t i ^ 2 with hE
        have hind : ∀ n : ℕ, E n ≤ E 0 + n * K' + e' * (n:ℝ)^2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have := hK' n (Nat.cast_nonneg n)
            push_cast
            simp only [hE] at ih this ⊢
            have := mul_nonneg he'0.le (Nat.cast_nonneg (α := ℝ) n)
            linarith
        set A := E 0 + K' ^ 2 / (4 * e') with hA
        have hE0 : 0 ≤ E 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hA0 : 0 ≤ A := by positivity
        set M := 1 + A with hM
        have hWn : ∀ n : ℕ, ∀ i, |W n i| ≤ M + ε / 2 * (n + 1) := by
          intro n i
          have h1 : W n i ^ 2 ≤ E n := Finset.single_le_sum (f := fun i => W n i ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i)
          have h2 := hind n
          have h3 : (n:ℝ) * K' ≤ e' * n^2 + K'^2 / (4 * e') := by
            have : (2 * e' * n - K')^2 ≥ 0 := sq_nonneg _
            have h4 : K'^2 / (4 * e') * (4 * e') = K'^2 := by field_simp
            have h9 : 0 ≤ 4 * e' * (e' * n^2 + K'^2 / (4 * e') - n * K') := by linarith
            have := (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 4 * e')).mp h9
            linarith
          have h5 : W n i ^ 2 ≤ (M + ε / 2 * (n + 1)) ^ 2 := by
            have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
            have h6 : e' * n^2 + e' * n^2 ≤ (ε/2)^2 * (n+1)^2 := by
              rw [he']; have := mul_nonneg (sq_nonneg ε) hn0; have := sq_nonneg ε; linarith
            have h7 : W n i ^ 2 ≤ A + (ε/2)^2 * (n+1)^2 := by
              have : E n ≤ A + (e' * n^2 + e' * n^2) := by rw [hA]; linarith
              linarith
            have hy : 0 ≤ ε / 2 * (n + 1) := by positivity
            have h8 : A + (ε/2)^2 * (n+1)^2 ≤ (M + ε / 2 * (n + 1)) ^ 2 := by
              rw [hM]; have := sq_nonneg A; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + A) hy; linarith
            linarith
          have hb : 0 ≤ M + ε / 2 * (n + 1) := by positivity
          by_contra hc; push_neg at hc
          have : (M + ε / 2 * (n + 1))^2 < |W n i| ^ 2 := by
            exact pow_lt_pow_left₀ hc hb (by norm_num)
          rw [sq_abs] at this; linarith
        refine ⟨M + G + ε / 2, fun t ht i => ?_⟩
        set n := ⌊t⌋₊ with hn
        have hn1 : (n:ℝ) ≤ t := Nat.floor_le ht
        have hn2 : t < n + 1 := Nat.lt_floor_add_one t
        have hc := hWclose n (Nat.cast_nonneg n) t hn1 hn2.le i
        have := hWn n i
        have := abs_sub_abs_le_abs_sub (W t i) (W n i)
        have := mul_le_mul_of_nonneg_left hn1 hε.le; have := mul_nonneg hε.le ht
        linarith
      intro i
      rw [Metric.tendsto_atTop]
      intro ε hε
      clear * - herr hWbd hε
      obtain ⟨K1, hK1⟩ := herr (ε/4) (by positivity)
      obtain ⟨K2, hK2⟩ := hWbd (ε/4) (by positivity)
      refine ⟨max 1 (4 * (|K1| + |K2|) / ε + 1), fun t ht => ?_⟩
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have ht2 : 4 * (|K1| + |K2|) / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
      have htpos : 0 < t := by linarith
      have e1 := hK1 t htpos.le i
      have e2 := hK2 t htpos.le i
      have hZ : |h.Z t i| ≤ ε / 2 * t + (|K1| + |K2|) := by
        have := abs_sub_abs_le_abs_sub (h.Z t i) (W t i)
        have := le_abs_self K1; have := le_abs_self K2
        linarith
      have hK : (|K1| + |K2|) < ε / 2 * t := by
        have : 4 * (|K1| + |K2|) / ε < t := by linarith
        rw [div_lt_iff₀ hε] at this; have := mul_pos htpos hε; linarith
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
      linarith
