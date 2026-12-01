-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_3_1_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:39.078239+00:00
-- url     : https://prove2.me/submissions/1a31580e-9a69-4705-a8a1-a707664aa13a

import Mathlib
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_prop31cmp
open RankBasedSDI.LoadBalancing

/-- If the regulator `z` increases on `(a, b]`, the reflected path `x` vanishes somewhere there. -/
theorem exists_zero_of_incr (x z : ℝ → ℝ) (hc : StieltjesComplementary x z)
    (hxc : ContinuousOn x (Set.Ici 0)) (hx : ∀ t : ℝ, 0 ≤ t → 0 ≤ x t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : z a < z b) : ∃ s ∈ Set.Ioc a b, x s = 0 := by
  obtain ⟨G, hG, hint⟩ := hc
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (x t)) (G.measure.restrict (Set.Ici 0)) :=
    (hxc.aemeasurable measurableSet_Ici).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff' hmeas).1 hint
  have hae' : ∀ᵐ s ∂(G.measure.restrict (Set.Ioc a b)), ENNReal.ofReal (x s) = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun s hs => le_trans ha hs.1.le) hae
  have hpos : G.measure (Set.Ioc a b) ≠ 0 := by
    rw [G.measure_Ioc, hG, hG, if_pos (le_trans ha hab), if_pos ha]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨s, hs, hs0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hae'
  refine ⟨s, hs, ?_⟩
  have h2 := ENNReal.ofReal_eq_zero.1 hs0
  exact le_antisymm h2 (hx s (le_trans ha hs.1.le))

/-- A function that does not increase over short steps does not increase. -/
theorem telescope (F : ℝ → ℝ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hF : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a ≤ δ → F b ≤ F a) : F t ≤ F 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg ht hδ.le) hn
  have htn : 0 ≤ t / n := div_nonneg ht hn0.le
  have hstep : t / n ≤ δ := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hnt : (n : ℝ) * (t / n) = t := by field_simp
  have key : ∀ k : ℕ, k ≤ n → F (k * (t / n)) ≤ F 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      refine le_trans (hF _ _ (by positivity) ?_ ?_ ?_) (ih (by omega))
      · push_cast; nlinarith
      · push_cast
        calc ((k : ℝ) + 1) * (t / n) ≤ n * (t / n) := by nlinarith
          _ = t := hnt
      · push_cast; nlinarith
  have := key n le_rfl
  rwa [hnt] at this

end Aux_RankBasedSDI_prop31cmp

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_prop31cmp in
theorem solution {N : ℕ} (X Y L M β γ : ℝ → Fin N → ℝ)
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0))
    (hY : ∀ i, ContinuousOn (fun t => Y t i) (Set.Ici 0))
    (hXnn : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ X t i)
    (hYnn : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ Y t i)
    (hL : ∀ i, IsC0Up (fun t => L t i)) (hM : ∀ i, IsC0Up (fun t => M t i))
    (hLc : ∀ i, StieltjesComplementary (fun t => X t i) (fun t => L t i))
    (hMc : ∀ i, StieltjesComplementary (fun t => Y t i) (fun t => M t i))
    (hβ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => β s i) (Set.Icc 0 t))
    (hγ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => γ s i) (Set.Icc 0 t))
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ i, X t i - Y t i =
      (∫ s in (0 : ℝ)..t, β s i) - (∫ s in (0 : ℝ)..t, γ s i) + L t i - M t i)
    (hmono : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))),
      ∑ i, (X s i - Y s i) * (β s i - γ s i) ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → X t = Y t := by
  -- interval integrability
  have hII : ∀ (f : ℝ → Fin N → ℝ),
      (∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => f s i) (Set.Icc 0 t)) →
      ∀ i (a b : ℝ), 0 ≤ a → a ≤ b → IntervalIntegrable (fun s => f s i) volume a b := by
    intro f hf i a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hf i b (ha.trans hab)).mono_set (fun s hs => ⟨ha.trans hs.1.le, hs.2⟩)
  have hgI : ∀ i (a b : ℝ), 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s => β s i - γ s i) volume a b :=
    fun i a b ha hab => (hII β hβ i a b ha hab).sub (hII γ hγ i a b ha hab)
  have hgaI : ∀ i (a b : ℝ), 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s => |β s i - γ s i|) volume a b :=
    fun i a b ha hab => (hgI i a b ha hab).abs
  -- increments of `V = X - Y`
  have hinc : ∀ i (a b : ℝ), 0 ≤ a → a ≤ b →
      (X b i - Y b i) - (X a i - Y a i) =
        (∫ s in a..b, (β s i - γ s i)) + (L b i - L a i) - (M b i - M a i) := by
    intro i a b ha hab
    have h1 := heq b (ha.trans hab) i
    have h2 := heq a ha i
    have e1 : (∫ s in (0 : ℝ)..b, β s i) - (∫ s in (0 : ℝ)..a, β s i) = ∫ s in a..b, β s i :=
      intervalIntegral.integral_interval_sub_left (hII β hβ i 0 b le_rfl (ha.trans hab))
        (hII β hβ i 0 a le_rfl ha)
    have e2 : (∫ s in (0 : ℝ)..b, γ s i) - (∫ s in (0 : ℝ)..a, γ s i) = ∫ s in a..b, γ s i :=
      intervalIntegral.integral_interval_sub_left (hII γ hγ i 0 b le_rfl (ha.trans hab))
        (hII γ hγ i 0 a le_rfl ha)
    have e3 : ∫ s in a..b, (β s i - γ s i) = (∫ s in a..b, β s i) - ∫ s in a..b, γ s i :=
      intervalIntegral.integral_sub (hII β hβ i a b ha hab) (hII γ hγ i a b ha hab)
    rw [e3]
    linarith
  -- the gauge `H`
  set H : ℝ → ℝ := fun s => ∑ i, ((∫ u in (0 : ℝ)..s, |β u i - γ u i|) + L s i + M s i)
    with hH
  have hHinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → H b - H a =
      ∑ i, ((∫ u in a..b, |β u i - γ u i|) + (L b i - L a i) + (M b i - M a i)) := by
    intro a b ha hab
    simp only [hH, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := intervalIntegral.integral_interval_sub_left (hgaI i 0 b le_rfl (ha.trans hab))
      (hgaI i 0 a le_rfl ha)
    linarith
  set φ : ℝ → ℝ := fun s => ∑ i, (X s i - Y s i) ^ 2 with hφ
  have hH0 : H 0 = 0 := by
    simp only [hH, intervalIntegral.integral_same, (hL _).2.2, (hM _).2.2, add_zero,
      Finset.sum_const_zero]
  have hV0 : ∀ i, X 0 i - Y 0 i = 0 := by
    intro i
    have := heq 0 le_rfl i
    simp only [intervalIntegral.integral_same, (hL i).2.2, (hM i).2.2] at this
    linarith
  have hφ0 : φ 0 = 0 := by simp only [hφ, hV0]; simp
  intro t ht
  have key : ∀ η : ℝ, 0 < η → φ t ≤ 6 * η * H t := by
    intro η hη
    have hcont : ContinuousOn (fun s => (X s, Y s)) (Set.Icc 0 t) :=
      ((continuousOn_pi.2 hX).prodMk (continuousOn_pi.2 hY)).mono Set.Icc_subset_Ici_self
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff_le] at huc
    obtain ⟨δ, hδ, hδc⟩ := huc η hη
    have osc : ∀ a s : ℝ, a ∈ Set.Icc 0 t → s ∈ Set.Icc 0 t → |a - s| ≤ δ → ∀ i,
        |X a i - X s i| ≤ η ∧ |Y a i - Y s i| ≤ η := by
      intro a s ha hs has i
      have h := hδc a ha s hs (by rw [Real.dist_eq]; exact has)
      rw [Prod.dist_eq, max_le_iff] at h
      refine ⟨?_, ?_⟩
      · have := (dist_le_pi_dist (X a) (X s) i).trans h.1
        rwa [Real.dist_eq] at this
      · have := (dist_le_pi_dist (Y a) (Y s) i).trans h.2
        rwa [Real.dist_eq] at this
    have step : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → b - a ≤ δ →
        φ b - φ a ≤ 6 * η * (H b - H a) := by
      intro a b ha hab hbt hba
      have haI : a ∈ Set.Icc 0 t := ⟨ha, hab.trans hbt⟩
      have hbI : b ∈ Set.Icc 0 t := ⟨ha.trans hab, hbt⟩
      have hsI : ∀ s ∈ Set.Icc a b, s ∈ Set.Icc 0 t ∧ |a - s| ≤ δ := by
        intro s hs
        refine ⟨⟨ha.trans hs.1, hs.2.trans hbt⟩, ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
      -- the drift term
      have hdrift : ∑ i, (X a i - Y a i) * (∫ s in a..b, (β s i - γ s i)) ≤
          2 * η * ∑ i, ∫ u in a..b, |β u i - γ u i| := by
        have e1 : ∑ i, (X a i - Y a i) * (∫ s in a..b, (β s i - γ s i)) =
            ∫ s in a..b, ∑ i, (X a i - Y a i) * (β s i - γ s i) := by
          rw [intervalIntegral.integral_finsetSum fun i _ => (hgI i a b ha hab).const_mul _]
          simp only [intervalIntegral.integral_const_mul]
        have e2 : 2 * η * ∑ i, ∫ u in a..b, |β u i - γ u i| =
            ∫ s in a..b, ∑ i, 2 * η * |β s i - γ s i| := by
          rw [intervalIntegral.integral_finsetSum fun i _ => (hgaI i a b ha hab).const_mul _]
          simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
        rw [e1, e2]
        refine intervalIntegral.integral_mono_ae_restrict hab ?_ ?_ ?_
        · have := IntervalIntegrable.sum Finset.univ
            (fun i (_ : i ∈ Finset.univ) => (hgI i a b ha hab).const_mul (X a i - Y a i))
          simpa only [Finset.sum_fn] using this
        · have := IntervalIntegrable.sum Finset.univ
            (fun i (_ : i ∈ Finset.univ) => (hgaI i a b ha hab).const_mul (2 * η))
          simpa only [Finset.sum_fn] using this
        · have hm' : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
              ∑ i, (X s i - Y s i) * (β s i - γ s i) ≤ 0 :=
            ae_restrict_of_ae_restrict_of_subset (fun s hs => ha.trans hs.1) hmono
          filter_upwards [hm', ae_restrict_mem measurableSet_Icc] with s hs hsab
          obtain ⟨hs0t, hsd⟩ := hsI s hsab
          calc ∑ i, (X a i - Y a i) * (β s i - γ s i)
              = ∑ i, (X s i - Y s i) * (β s i - γ s i) +
                  ∑ i, ((X a i - Y a i) - (X s i - Y s i)) * (β s i - γ s i) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
            _ ≤ 0 + ∑ i, 2 * η * |β s i - γ s i| := by
                refine add_le_add hs (Finset.sum_le_sum fun i _ => ?_)
                obtain ⟨h1, h2⟩ := osc a s haI hs0t hsd i
                have h3 : |(X a i - Y a i) - (X s i - Y s i)| ≤ 2 * η := by
                  calc |(X a i - Y a i) - (X s i - Y s i)|
                      = |(X a i - X s i) - (Y a i - Y s i)| := by ring_nf
                    _ ≤ |X a i - X s i| + |Y a i - Y s i| := abs_sub _ _
                    _ ≤ 2 * η := by linarith
                calc ((X a i - Y a i) - (X s i - Y s i)) * (β s i - γ s i)
                    ≤ |((X a i - Y a i) - (X s i - Y s i)) * (β s i - γ s i)| := le_abs_self _
                  _ = |(X a i - Y a i) - (X s i - Y s i)| * |β s i - γ s i| := abs_mul _ _
                  _ ≤ 2 * η * |β s i - γ s i| :=
                    mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
            _ = ∑ i, 2 * η * |β s i - γ s i| := zero_add _
      -- per-coordinate bound for the remaining terms
      have hper : ∀ i, (X b i - Y b i) ^ 2 - (X a i - Y a i) ^ 2 -
          2 * ((X a i - Y a i) * (∫ s in a..b, (β s i - γ s i))) ≤
          2 * η * (∫ u in a..b, |β u i - γ u i|) + 4 * η * (L b i - L a i) +
            4 * η * (M b i - M a i) := by
        intro i
        set v := X a i - Y a i with hv
        set I := ∫ s in a..b, (β s i - γ s i) with hI
        set J := ∫ u in a..b, |β u i - γ u i| with hJ
        set l := L b i - L a i with hl
        set m := M b i - M a i with hm
        set d := (X b i - Y b i) - (X a i - Y a i) with hd
        have hdI : d = I + l - m := hinc i a b ha hab
        have hl0 : 0 ≤ l := by
          have := (hL i).2.1 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
          simp only at this
          linarith
        have hm0 : 0 ≤ m := by
          have := (hM i).2.1 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
          simp only at this
          linarith
        have hIJ : |I| ≤ J := intervalIntegral.abs_integral_le_integral_abs hab
        have hvl : v * l ≤ η * l := by
          rcases hl0.lt_or_eq with hlpos | hleq
          · obtain ⟨s, hs, hs0⟩ := exists_zero_of_incr (fun t => X t i) (fun t => L t i)
              (hLc i) (hX i) (fun t ht => hXnn t ht i) ha hab (by show _ < _; linarith)
            have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
            obtain ⟨hs0t, hsd⟩ := hsI s hsab
            have h1 := (osc a s haI hs0t hsd i).1
            have hs0' : _ = (0:ℝ) := hs0
            rw [hs0', sub_zero] at h1
            have hYa := hYnn a ha i
            have : v ≤ η := by
              rw [hv]; linarith [le_abs_self (X a i)]
            exact mul_le_mul_of_nonneg_right this hlpos.le
          · rw [← hleq]; simp
        have hvm : -v * m ≤ η * m := by
          rcases hm0.lt_or_eq with hmpos | hmeq
          · obtain ⟨s, hs, hs0⟩ := exists_zero_of_incr (fun t => Y t i) (fun t => M t i)
              (hMc i) (hY i) (fun t ht => hYnn t ht i) ha hab (by show _ < _; linarith)
            have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
            obtain ⟨hs0t, hsd⟩ := hsI s hsab
            have h1 := (osc a s haI hs0t hsd i).2
            have hs0' : _ = (0:ℝ) := hs0
            rw [hs0', sub_zero] at h1
            have hXa := hXnn a ha i
            have : -v ≤ η := by
              rw [hv]; linarith [le_abs_self (Y a i)]
            exact mul_le_mul_of_nonneg_right this hmpos.le
          · rw [← hmeq]; simp
        have hdd : |d| ≤ 2 * η := by
          obtain ⟨h1, h2⟩ := osc a b haI hbI (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hba) i
          calc |d| = |(X a i - X b i) - (Y a i - Y b i)| := by
                rw [hd, ← abs_neg]; ring_nf
            _ ≤ |X a i - X b i| + |Y a i - Y b i| := abs_sub _ _
            _ ≤ 2 * η := by linarith
        have hdle : |d| ≤ J + l + m := by
          rw [hdI]
          calc |I + l - m| ≤ |I + l| + |m| := abs_sub _ _
            _ ≤ |I| + |l| + |m| := by linarith [abs_add_le I l]
            _ = |I| + l + m := by rw [abs_of_nonneg hl0, abs_of_nonneg hm0]
            _ ≤ J + l + m := by linarith
        have hsq : d ^ 2 ≤ 2 * η * |d| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg d]
        have hηd : η * |d| ≤ η * J + η * l + η * m := by
          have := mul_le_mul_of_nonneg_left hdle hη.le
          linarith [mul_add η (J + l) m, mul_add η J l]
        have hexp : (X b i - Y b i) ^ 2 - v ^ 2 = 2 * v * d + d ^ 2 := by
          rw [hd, hv]; ring
        have hvd : v * d = v * I + v * l - v * m := by rw [hdI]; ring
        rw [hexp]
        linear_combination 2 * hvl + 2 * hvm + hsq + 2 * hηd + 2 * hvd
      have hJ0 : ∀ i, 0 ≤ ∫ u in a..b, |β u i - γ u i| :=
        fun i => intervalIntegral.integral_nonneg hab (fun u _ => abs_nonneg _)
      have hl0 : ∀ i, 0 ≤ L b i - L a i := fun i => by
        have := (hL i).2.1 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
        simp only at this; linarith
      have hm0 : ∀ i, 0 ≤ M b i - M a i := fun i => by
        have := (hM i).2.1 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
        simp only at this; linarith
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
      rw [hHinc a b ha hab, Finset.mul_sum]
      simp only [hφ]
      have hsplit : ∑ i, ((X b i - Y b i) ^ 2 - (X a i - Y a i) ^ 2 -
          2 * ((X a i - Y a i) * (∫ s in a..b, (β s i - γ s i)))) =
          (∑ i, (X b i - Y b i) ^ 2 - ∑ i, (X a i - Y a i) ^ 2) -
            2 * ∑ i, (X a i - Y a i) * (∫ s in a..b, (β s i - γ s i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      rw [hsplit] at hsum
      have hrhs : ∑ i, (2 * η * (∫ u in a..b, |β u i - γ u i|) + 4 * η * (L b i - L a i) +
            4 * η * (M b i - M a i)) + 4 * η * ∑ i, ∫ u in a..b, |β u i - γ u i| ≤
          ∑ i, 6 * η * ((∫ u in a..b, |β u i - γ u i|) + (L b i - L a i) + (M b i - M a i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [hJ0 i, hl0 i, hm0 i]
      linarith
    have := telescope (fun s => φ s - 6 * η * H s) ht hδ
      (fun a b ha hab hbt hba => by have := step a b ha hab hbt hba; linarith)
    simp only [hφ0, hH0] at this
    linarith
  have hφt : φ t ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    rcases le_or_gt (H t) 0 with hH | hH
    · have := key 1 one_pos; nlinarith
    · have := key (φ t / (12 * H t)) (by positivity)
      have e : 6 * (φ t / (12 * H t)) * H t = φ t / 2 := by field_simp; ring
      rw [e] at this
      linarith
  have hφnn : ∀ i, (X t i - Y t i) ^ 2 = 0 := by
    intro i
    have hle := Finset.single_le_sum (f := fun i => (X t i - Y t i) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have : φ t = ∑ i, (X t i - Y t i) ^ 2 := rfl
    linarith [sq_nonneg (X t i - Y t i)]
  funext i
  have := hφnn i
  have : X t i - Y t i = 0 := by simpa using this
  linarith
