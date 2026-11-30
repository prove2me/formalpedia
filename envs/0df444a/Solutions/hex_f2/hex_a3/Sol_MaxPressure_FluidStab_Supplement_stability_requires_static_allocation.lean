-- Prove2me | solution 1 for MaxPressure.FluidStab.Supplement.stability_requires_static_allocation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:44.311074+00:00
-- url     : https://prove2.me/submissions/5195e43e-eaef-402f-b50e-7901173617b2

import Mathlib
import Definitions.hex_85.hex_f5.Def_MaxPressure_FluidStab_Supplement_Histories

open MaxPressure
open MaxPressure.FluidStab
open MaxPressure.FluidStab.Supplement

open MeasureTheory Filter Topology

theorem solution
    {I J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : FluidStab.Network I J K) (P : Throughput.Primitives I J Ω)
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (hN : N.Standing) (hP : P.Valid (throughputNetwork N) Pr)
    (hstable : ∃ p : Policy I J Ω,
      Admissible N P Pr p false ∧ IntegerPolicy N Pr p false ∧ Stable N Pr p false) :
    SAPFeasible N := by
      classical
      obtain ⟨p, hadm, hint, hst⟩ := hstable
      obtain ⟨hA01, hB01, hBne, hIO, hAk, hAin, ⟨j0, hj0⟩, hinK, hm, hPnn, hP00⟩ := hN
      obtain ⟨heta, _, _, hPhiB, hPhi00, hPhisum, hPhi0, hPhimono, hgood⟩ := hP
      have hI : 0 < I := by
        rcases Nat.eq_zero_or_pos I with h | h
        · exfalso
          subst h
          obtain ⟨ω, -⟩ := hgood.exists
          have h1 := hPhisum j0 0 1 ω le_rfl hj0.1
          rw [Fin.sum_univ_one] at h1
          have h2 := hPhi00 j0 1 ω le_rfl
          have : (0 : Fin (0+1)) = 0 := rfl
          omega
        · exact h
      let s : InitialState I J := ⟨fun _ => 0, fun _ => none, fun _ _ => 0, fun _ _ => ⟨1, by omega⟩⟩
      have hs : s.Legal N false := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j r hr; simp [s] at hr
        · intro j i hr; simp [s] at hr
        · intro j j' i _ hr; simp [s] at hr
        · intro j i hr; simp [s] at hr
        · intro j; left
          intro h
          have := congrArg Fin.val h
          simp [s] at this
        · intro h; simp at h
      obtain ⟨ω, hL, hIω, hSω, hG⟩ :=
        (((hadm s hs).2).and ((hint s hs).and ((hst s hs).and hgood))).exists
      obtain ⟨-, -, -, -, -, -, hV, -, hTint, hrate, -, -, -, -, hZeq, _⟩ := hL

      set h := p s ω with hh
      have hle1 : ∀ a ∈ allocSet N, ∀ j, a j ≤ 1 := by
        intro a ha j
        obtain ⟨k, hk⟩ := hAk j
        have h1 := ha.2.1 k
        calc a j = N.A k j * a j := by rw [hk, one_mul]
          _ ≤ ∑ j', N.A k j' * a j' :=
              Finset.single_le_sum (f := fun j' => N.A k j' * a j')
                (fun j' _ => mul_nonneg (by rcases hA01 k j' with h|h <;> simp [h]) (ha.1 j'))
                (Finset.mem_univ j)
          _ ≤ 1 := h1
      have hfin : (integerAllocs N).Finite := by
        apply (Set.finite_range (fun (b : Fin J → Fin 2) => fun j => ((b j : ℕ) : ℝ))).subset
        intro a ha
        obtain ⟨ha1, ha2⟩ := ha
        refine ⟨fun j => ⟨(ha2 j).choose, ?_⟩, ?_⟩
        · have e := (ha2 j).choose_spec
          have := hle1 a ha1 j
          rw [e] at this
          have : (ha2 j).choose ≤ 1 := by exact_mod_cast this
          omega
        · funext j
          exact ((ha2 j).choose_spec).symm
      set F := hfin.toFinset with hFdef
      have hF : (F : Set _) = integerAllocs N := hfin.coe_toFinset
      have hint' : ∀ t, 0 ≤ t → ∀ j, IntegrableOn (fun u => h.rate u j) (Set.Icc 0 t) volume :=
        fun t ht j => ((hTint j).2.2 t ht).1
      have hconv : ∀ t, 0 < t → (fun j => h.T t j / t) ∈ convexHull ℝ (F : Set (Fin J → ℝ)) := by
        intro t ht
        have hvec : IntegrableOn (fun u => h.rate u) (Set.Icc 0 t) volume :=
          integrable_pi_iff.2 (hint' t ht.le)
        have hmem := Convex.set_average_mem (convex_convexHull ℝ _)
          (F.finite_toSet.isCompact_convexHull ℝ).isClosed (μ := volume) (t := Set.Icc 0 t)
          (f := fun u => h.rate u) (by simp; linarith) (by simp) ?_ hvec
        · convert hmem using 1
          funext j
          rw [setAverage_eq, Pi.smul_apply, eval_integral (hint' t ht.le) j,
            ((hTint j).2.2 t ht.le).2, intervalIntegral.integral_of_le ht.le,
            integral_Icc_eq_integral_Ioc]
          simp [ht.le]
          field_simp
        · rw [ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall (fun u hu =>
            subset_convexHull ℝ _ (by rw [hF]; exact hIω u hu.1))
      have hlim : Tendsto (fun t => Matrix.mulVec (R N) (fun j => h.T t j / t)) atTop (𝓝 0) := by
        have hL : ∀ (u : ℕ → ℝ) (c : ℝ), Tendsto (fun n : ℕ => u n / n) atTop (𝓝 c) →
            ∀ (g : ℝ → ℕ) (B : ℝ), (∀ᶠ t in atTop, (g t : ℝ) ≤ B * t) →
              Tendsto (fun t => (u (g t) - c * g t) / t) atTop (𝓝 0) := by
          intro u c hu g B hg
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hδ : 0 < ε / (2 * (|B| + 1)) := by positivity
          obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hu) _ hδ)
          set C := ∑ n ∈ Finset.range (N0 + 1), |u n - c * n| with hCdef
          have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hbd : ∀ n : ℕ, |u n - c * n| ≤ ε / (2 * (|B| + 1)) * n + C := by
            intro n
            by_cases hn : n ≤ N0
            · have h1 : |u n - c * n| ≤ C := Finset.single_le_sum (f := fun n => |u n - c * n|)
                (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
              have : 0 ≤ ε / (2 * (|B| + 1)) * n := by positivity
              linarith
            · have hn1 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have h1 := hN0 n (by omega)
              rw [Real.dist_eq] at h1
              have h2 : u n / n - c = (u n - c * n) / n := by field_simp
              rw [h2, abs_div, abs_of_pos hn1, div_lt_iff₀ hn1] at h1
              linarith
          filter_upwards [hg, eventually_gt_atTop (max 0 (2 * C / ε))] with t hgt ht
          have htpos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
          have h1 := hbd (g t)
          have hg0 : (0:ℝ) ≤ g t := Nat.cast_nonneg _
          have hgB : (g t : ℝ) ≤ |B| * t :=
            le_trans hgt (mul_le_mul_of_nonneg_right (le_abs_self B) htpos.le)
          have h2 : 2 * C / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
          rw [div_lt_iff₀ hε] at h2
          have h3 : ε / (2 * (|B| + 1)) * g t ≤ ε / 2 * t := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left hgB hε.le
            nlinarith [abs_nonneg B]
          linarith
        have hTle : ∀ t, 0 ≤ t → ∀ j, h.T t j ≤ t := by
          intro t ht j
          rcases ht.lt_or_eq with ht | ht
          · obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 (hconv t ht)
            have e := congrFun hwx j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
            have : h.T t j / t ≤ 1 := by
              rw [← e, ← hw1]
              apply Finset.sum_le_sum
              intro y hy
              have hy' : y ∈ integerAllocs N := by rw [← hF]; exact hy
              have := hle1 y hy'.1 j
              nlinarith [hw0 y hy]
            rwa [div_le_one ht] at this
          · subst ht; rw [(hTint j).2.1]
        set V : Fin J → ℕ → ℝ := fun j n =>
          BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) n with hVdef
        have hV' : ∀ j t, 0 ≤ t → V j (finished h j t) ≤ h.T t j ∧
            h.T t j ≤ V j (finished h j t + 1) := hV
        have hVlim : ∀ j, Tendsto (fun n : ℕ => V j n / n) atTop (𝓝 (N.m j)) := hG.1
        have hPhilim : ∀ j i i', Tendsto (fun l : ℕ => (P.Phi j i i' l ω : ℝ) / l) atTop
            (𝓝 (N.P j i i')) := hG.2
        have hfB : ∀ j, ∃ B : ℝ, ∀ᶠ t in atTop, (finished h j t : ℝ) ≤ B * t := by
          intro j
          have hmj := hm j
          obtain ⟨N1, hN1⟩ := eventually_atTop.1
            ((hVlim j).eventually (lt_mem_nhds (half_lt_self hmj)))
          refine ⟨2 / N.m j + N1, ?_⟩
          filter_upwards [eventually_ge_atTop 1] with t ht
          set n := finished h j t
          have hT := (hV' j t (by linarith)).1
          have hTt := hTle t (by linarith) j
          by_cases hn : N1 ≤ n ∧ 1 ≤ n
          · have h1 := hN1 n hn.1
            have hn1 : (0:ℝ) < n := by exact_mod_cast hn.2
            rw [lt_div_iff₀ hn1] at h1
            have : (n:ℝ) ≤ 2 / N.m j * t := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hmj]; nlinarith
            have : (0:ℝ) ≤ N1 * t := by positivity
            nlinarith
          · have : (n : ℝ) ≤ N1 := by
              push Not at hn
              by_cases h1 : N1 ≤ n
              · have := hn h1
                have : n = 0 := by omega
                simp [this]
              · exact_mod_cast (by omega : n ≤ N1)
            have : (N1:ℝ) ≤ N1 * t := by nlinarith [(Nat.cast_nonneg N1 : (0:ℝ) ≤ N1)]
            have : 0 ≤ 2 / N.m j * t := by
              have := hmj.le
              positivity
            nlinarith
        have hE1 : ∀ j, Tendsto (fun t => ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j) / t)
            atTop (𝓝 0) := by
          intro j
          obtain ⟨B, hB⟩ := hfB j
          have hlo := hL (V j) (N.m j) (hVlim j) (fun t => finished h j t) B hB
          have hhi := hL (V j) (N.m j) (hVlim j) (fun t => finished h j t + 1) (B + 1)
            (by filter_upwards [hB, eventually_ge_atTop 1] with t h1 h2; push_cast; linarith)
          have hmt : Tendsto (fun t : ℝ => N.m j / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hmid : Tendsto (fun t => (h.T t j - N.m j * finished h j t) / t) atTop (𝓝 0) := by
            have hhi' := hhi.add hmt
            rw [add_zero] at hhi'
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi'
            · filter_upwards [eventually_gt_atTop 0] with t ht
              apply div_le_div_of_nonneg_right _ ht.le
              linarith [(hV' j t ht.le).1]
            · filter_upwards [eventually_gt_atTop 0] with t ht
              rw [← add_div]
              apply div_le_div_of_nonneg_right _ ht.le
              have := (hV' j t ht.le).2
              push_cast
              linarith
          have := hmid.const_mul (-FluidStab.μ N j)
          rw [mul_zero] at this
          refine this.congr' ?_
          filter_upwards with t
          have := (hm j).ne'
          simp only [FluidStab.μ]
          field_simp
          ring
        have hE2 : ∀ j i' i, Tendsto (fun t =>
            ((P.Phi j i' i (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
              N.P j i' i * ((finished h j t * if N.B j i' = 1 then 1 else 0 : ℕ) : ℝ)) / t)
            atTop (𝓝 0) := by
          intro j i' i
          obtain ⟨B, hB⟩ := hfB j
          exact hL (fun l => (P.Phi j i' i l ω : ℝ)) (N.P j i' i) (hPhilim j i' i) _ (|B|) (by
            filter_upwards [hB, eventually_ge_atTop 0] with t h1 h2
            have : ((finished h j t * if N.B j i' = 1 then 1 else 0 : ℕ) : ℝ) ≤ finished h j t := by
              split_ifs <;> simp
            nlinarith [le_abs_self B])
        have hcast : ∀ j i' t, ((finished h j t * if N.B j i' = 1 then 1 else 0 : ℕ) : ℝ) =
            finished h j t * N.B j i' := by
          intro j i' t; rcases hB01 j i' with hb|hb <;> simp [hb]
        rw [tendsto_pi_nhds]
        intro i
        have hZ : ∀ t, 0 ≤ t → h.Z t i = ∑ i', ∑ j, (P.Phi j i' i.succ
            (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
            ∑ j, (finished h j t : ℝ) * N.B j i.succ := by
          intro t ht; have := hZeq t i ht; simpa [s, delayedPrimitives] using this
        set G : ℝ → ℝ := fun t => ∑ i', ∑ j, ((((P.Phi j i' i.succ
            (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
            N.P j i' i.succ * ((finished h j t * if N.B j i' = 1 then 1 else 0 : ℕ) : ℝ)) / t) +
            N.P j i' i.succ * N.B j i' *
              (((finished h j t : ℝ) - FluidStab.μ N j * h.T t j) / t)) -
            ∑ j, N.B j i.succ * (((finished h j t : ℝ) - FluidStab.μ N j * h.T t j) / t) with hGdef
        have hGlim : Tendsto G atTop (𝓝 0) := by
          have := ((tendsto_finsetSum Finset.univ fun i' _ => tendsto_finsetSum Finset.univ fun j _ =>
            (hE2 j i' i.succ).add ((hE1 j).const_mul (N.P j i' i.succ * N.B j i'))).sub
            (tendsto_finsetSum Finset.univ fun j _ => (hE1 j).const_mul (N.B j i.succ)))
          simp only [mul_zero, add_zero, Finset.sum_const_zero, sub_zero] at this
          exact this
        have hZt := hSω i
        have := hGlim.sub hZt
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        show G t - h.Z t i / t = _
        rw [hZ t ht.le]
        simp only [G, Matrix.mulVec, dotProduct, FluidStab.R, hcast]
        have key : ∀ (a c : Fin (I+1) → Fin J → ℝ) (b d r1 : Fin J → ℝ)
            (r2 : Fin J → Fin (I+1) → ℝ),
            (∀ i' j, a i' j - c i' j / t = - r2 j i') → (∀ j, d j / t - b j = r1 j) →
            (∑ i', ∑ j, a i' j) - ∑ j, b j - ((∑ i', ∑ j, c i' j) - ∑ j, d j) / t =
              ∑ j, (r1 j - ∑ i', r2 j i') := by
          intro a c b d r1 r2 h1 h2
          have e1 : (∑ i', ∑ j, a i' j) - (∑ i', ∑ j, c i' j) / t = - ∑ j, ∑ i', r2 j i' := by
            rw [Finset.sum_comm (f := fun j i' => r2 j i'), ← Finset.sum_neg_distrib,
              Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => h1 i' j
          have e2 : (∑ j, d j) / t - ∑ j, b j = ∑ j, r1 j := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => h2 j
          rw [Finset.sum_sub_distrib]
          linear_combination e1 + e2
        refine Eq.trans (key _ _ _ _ (fun j => FluidStab.μ N j * N.B j i.succ * (h.T t j / t))
          (fun j i' => FluidStab.μ N j * (N.B j i' * N.P j i' i.succ) * (h.T t j / t)) ?_ ?_) ?_
        · intro i' j
          ring
        · intro j
          ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      have hK : IsClosed ((R N).mulVec '' convexHull ℝ (F : Set (Fin J → ℝ))) :=
        ((F.finite_toSet.isCompact_convexHull ℝ).image
          (continuous_const.matrix_mulVec continuous_id)).isClosed
      have h0 := hK.mem_of_tendsto hlim
        (by filter_upwards [eventually_gt_atTop 0] with t ht using ⟨_, hconv t ht, rfl⟩)
      obtain ⟨x, hx, hRx⟩ := h0
      obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
      refine ⟨F, w, hF, hw0, hw1, ?_⟩
      convert hRx using 2
      rw [← hwx]
      funext j
      simp [Finset.sum_apply, mul_comm]
