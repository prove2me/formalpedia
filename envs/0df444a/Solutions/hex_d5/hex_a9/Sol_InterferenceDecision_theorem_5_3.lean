-- Prove2me | solution 1 for InterferenceDecision.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:38.708488+00:00
-- url     : https://prove2.me/submissions/8cac79e2-fd1c-4c7a-8fbc-9c6dd29116da

import Mathlib
import Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao
import Theorems.hex_7e.hex_3f.Thm_InterferenceDecision_cr_sigmaUB_ge_term
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec

open Filter Topology Finset InterferenceDecision


namespace T53p

/-- If `f K > 0` for all `K ≥ 1` and `C γ^K ≤ f K` eventually, then for some `C' > 0` for all `K ≥ 1`. -/
theorem ev_to_all (f : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hpos : ∀ K, 1 ≤ K → 0 < f K) :
    ∀ K0 : ℕ, ∀ C : ℝ, 0 < C → (∀ K, K0 ≤ K → C * γ ^ K ≤ f K) →
      ∃ C', 0 < C' ∧ ∀ K, 1 ≤ K → C' * γ ^ K ≤ f K := by
  intro K0
  induction K0 with
  | zero => intro C hC h; exact ⟨C, hC, fun K _ => h K (Nat.zero_le _)⟩
  | succ n ih =>
    intro C hC h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact ⟨C, hC, fun K hK => h K hK⟩
    · have hfn := hpos n hn
      have hg : 0 < γ ^ n := pow_pos hγ n
      apply ih (min C (f n / γ ^ n)) (lt_min hC (div_pos hfn hg))
      intro K hK
      rcases Nat.lt_or_ge n K with h1 | h1
      · calc min C (f n / γ ^ n) * γ ^ K ≤ C * γ ^ K :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hγ K).le
          _ ≤ f K := h K h1
      · have : K = n := le_antisymm h1 hK
        subst this
        calc min C (f K / γ ^ K) * γ ^ K ≤ f K / γ ^ K * γ ^ K :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le
          _ = f K := div_mul_cancel₀ _ hg.ne'

/-- Exponential beats the square: `c^(K/m) / (K+1)^2 ≥ C γ^K`. -/
theorem growth (c : ℝ) (hc : 1 < c) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 1 < γ ∧ ∀ K : ℕ, C * γ ^ K ≤ c ^ (K / m) / ((K : ℝ) + 1) ^ 2 := by
  set n : ℕ := 4 * m with hn
  have hn0 : n ≠ 0 := by omega
  set θ : ℝ := c ^ ((n : ℝ)⁻¹) with hθ
  have hθ1 : 1 < θ := Real.one_lt_rpow hc (by positivity)
  have hθn : θ ^ n = c := Real.rpow_inv_natCast_pow (by linarith) hn0
  set μ : ℝ := min 1 (θ - 1) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by linarith)
  refine ⟨μ ^ 2 / θ ^ n, by positivity, θ ^ 2, by nlinarith, ?_⟩
  intro K
  have hθ0 : 0 < θ := by linarith
  -- θ^K ≥ μ (K+1)
  have hB : μ * ((K : ℝ) + 1) ≤ θ ^ K := by
    have h1 : 1 + (K : ℝ) * (θ - 1) ≤ (1 + (θ - 1)) ^ K := one_add_mul_le_pow (by linarith) K
    have h2 : μ * ((K : ℝ) + 1) ≤ 1 + (K : ℝ) * (θ - 1) := by
      have := min_le_left 1 (θ - 1); have := min_le_right 1 (θ - 1)
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    calc μ * ((K : ℝ) + 1) ≤ 1 + (K : ℝ) * (θ - 1) := h2
      _ ≤ (1 + (θ - 1)) ^ K := h1
      _ = θ ^ K := by ring_nf
  -- c^(K/m) * θ^n ≥ θ^(4K)
  have hL : 4 * K ≤ n * (K / m) + n := by
    have := Nat.div_add_mod K m
    have := Nat.mod_lt K (show m > 0 by omega)
    rw [hn]; nlinarith
  have hcL : θ ^ (4 * K) ≤ c ^ (K / m) * θ ^ n := by
    rw [← hθn, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hθ1.le hL
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have e1 : θ ^ (4 * K) = (θ ^ K) ^ 2 * (θ ^ 2) ^ K := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hsq : (μ * ((K : ℝ) + 1)) ^ 2 ≤ (θ ^ K) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hB 2
  have hpos : 0 < θ ^ n := by positivity
  have key : μ ^ 2 * (θ ^ 2) ^ K * ((K : ℝ) + 1) ^ 2 ≤ c ^ (K / m) * θ ^ n := by
    calc μ ^ 2 * (θ ^ 2) ^ K * ((K : ℝ) + 1) ^ 2 = (μ * ((K : ℝ) + 1)) ^ 2 * (θ ^ 2) ^ K := by ring
      _ ≤ (θ ^ K) ^ 2 * (θ ^ 2) ^ K := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = θ ^ (4 * K) := e1.symm
      _ ≤ c ^ (K / m) * θ ^ n := hcL
  calc μ ^ 2 / θ ^ n * (θ ^ 2) ^ K * ((K : ℝ) + 1) ^ 2
      = (μ ^ 2 * (θ ^ 2) ^ K * ((K : ℝ) + 1) ^ 2) / θ ^ n := by ring
    _ ≤ (c ^ (K / m) * θ ^ n) / θ ^ n := div_le_div_of_nonneg_right key hpos.le
    _ = c ^ (K / m) := by field_simp

end T53p


namespace T53p

theorem exists_s0 (lb : ℝ) (pb0 tb : ℝ → ℝ) (hct : ContinuousOn tb (Set.Icc 0 1)) (ht0 : tb 0 = 0)
    (hpos : 0 < lb * pb0 (1 / 2)) :
    ∃ s0 : ℝ, 0 < s0 ∧ s0 ≤ 1 / 4 ∧ tb (2 * s0) < lb * pb0 (1 / 2) := by
  have hc := (hct 0 ⟨le_refl 0, zero_le_one⟩)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc _ hpos
  refine ⟨min (1 / 4) (δ / 4), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  have h1 := min_le_left (1 / 4 : ℝ) (δ / 4)
  have h2 := min_le_right (1 / 4 : ℝ) (δ / 4)
  have h3 : 0 < min (1 / 4 : ℝ) (δ / 4) := lt_min (by norm_num) (by linarith)
  have := hδ' (x := 2 * min (1 / 4) (δ / 4)) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq, ht0, sub_zero] at this
  exact lt_of_le_of_lt (le_abs_self _) this

theorem exists_s1 (lb : ℝ) (pb0 tb : ℝ → ℝ) (hlb : 0 < lb) (hc0 : ContinuousOn pb0 (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (hpos : 0 < tb (1 / 2)) :
    ∃ s : ℝ, 1 / 2 < s ∧ s < 1 ∧ lb * pb0 s < tb (1 / 2) := by
  have hc := (hc0 1 ⟨zero_le_one, le_refl 1⟩)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (tb (1 / 2) / lb) (div_pos hpos hlb)
  set s := max (3 / 4 : ℝ) (1 - δ / 2) with hs
  have h1 := le_max_left (3 / 4 : ℝ) (1 - δ / 2)
  have h2 := le_max_right (3 / 4 : ℝ) (1 - δ / 2)
  have h3 : s < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨s, by linarith, h3, ?_⟩
  have := hδ' (x := s) ⟨by linarith, h3.le⟩
    (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  rw [Real.dist_eq, h10, sub_zero] at this
  have h4 : pb0 s < tb (1 / 2) / lb := lt_of_le_of_lt (le_abs_self _) this
  rw [lt_div_iff₀ hlb] at h4
  linarith

theorem exists_gap (pb0 pb1 : ℝ → ℝ) (lb a : ℝ) (hlb : 0 < lb) (ha0 : 0 < a)
    (hc0 : ContinuousOn pb0 (Set.Icc 0 1)) (hc1 : ContinuousOn pb1 (Set.Icc 0 1))
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (s2 : ℝ) (hs2 : 0 ≤ s2) (hs2' : s2 < 1) :
    ∃ G : ℝ, 0 < G ∧ ∀ s ∈ Set.Icc 0 s2, G ≤ lb * a * (pb1 s - pb0 s) := by
  have hsub : Set.Icc 0 s2 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hs2'.le
  have hcont : ContinuousOn (fun s => lb * a * (pb1 s - pb0 s)) (Set.Icc 0 s2) :=
    (continuousOn_const.mul ((hc1.mono hsub).sub (hc0.mono hsub)))
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc).exists_isMinOn (Set.nonempty_Icc.2 hs2) hcont
  refine ⟨lb * a * (pb1 x - pb0 x), ?_, fun s hs => hmin hs⟩
  have := hp x ⟨hx.1, lt_of_le_of_lt hx.2 hs2'⟩
  have : 0 < pb1 x - pb0 x := by linarith
  positivity

theorem exists_uc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ → |f u - f v| < η := by
  have := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at this
  obtain ⟨δ, hδ, h⟩ := this η hη
  exact ⟨δ, hδ, fun u hu v hv huv => by
    have := h u hu v hv (by rw [Real.dist_eq]; exact huv); rwa [Real.dist_eq] at this⟩

end T53p


namespace T53p

theorem cast_stateOf (K j : ℕ) (hj : j ≤ K) : (((stateOf K j : Fin (K + 1)) : ℕ) : ℝ) = j := by
  simp [stateOf, Nat.min_eq_left hj]

theorem scaled_valid (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb)
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (hd0 : StrictAntiOn pb0 (Set.Icc 0 1)) (hd1 : StrictAntiOn pb1 (Set.Icc 0 1))
    (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s) (htm : MonotoneOn tb (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (h11 : pb1 1 = 0) (ht0 : tb 0 = 0) (K : ℕ) (hK : 1 ≤ K) :
    (scaledPlatform K lb pb0 pb1 tb).Valid ∧ (scaledPlatform K lb pb0 pb1 tb).StrictlyPositive := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have mem : ∀ x : Fin (K + 1), ((x : ℕ) : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hKpos]; exact_mod_cast Nat.lt_succ_iff.mp x.2
  have lt1 : ∀ x : Fin (K + 1), x ≠ Fin.last K → ((x : ℕ) : ℝ) / K ∈ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hKpos]
    have : (x : ℕ) ≠ K := fun h => hx (Fin.ext h)
    have : (x : ℕ) < K := by omega
    exact_mod_cast this
  have lastv : ((Fin.last K : ℕ) : ℝ) / K = 1 := by simp [div_self hKpos.ne']
  have sa : ∀ f : ℝ → ℝ, StrictAntiOn f (Set.Icc 0 1) →
      StrictAnti (fun x : Fin (K + 1) => f (((x : ℕ) : ℝ) / K)) := by
    intro f hf x y hxy
    apply hf (mem x) (mem y)
    apply div_lt_div_of_pos_right _ hKpos
    exact_mod_cast hxy
  have book : ∀ f : ℝ → ℝ, StrictAntiOn f (Set.Icc 0 1) → f 1 = 0 →
      (∀ x : Fin (K + 1), x ≠ Fin.last K → f (((x : ℕ) : ℝ) / K) < 1) →
      BookingAssumption (fun x : Fin (K + 1) => f (((x : ℕ) : ℝ) / K)) := by
    intro f hf h1 hlt
    refine ⟨sa f hf, by simp only; rw [lastv, h1], fun k => ?_⟩
    by_cases hk : k = Fin.last K
    · subst hk; simp only; rw [lastv, h1]; norm_num
    · exact (hlt k hk).le
  refine ⟨⟨hK, (mul_pos hKpos hlb : (0:ℝ) < K * lb), book pb0 hd0 h10 (fun x hx => by
      have := hp _ (lt1 x hx); linarith), book pb1 hd1 h11 (fun x hx => (hp _ (lt1 x hx)).2.2),
      ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · show (K : ℝ) * tb (((0 : Fin (K + 1)) : ℕ) / K) = 0
    simp [ht0]
  · intro k hk
    show 0 < (K : ℝ) * tb (((k : ℕ) : ℝ) / K)
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    have hk1 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    exact mul_pos hKpos (ht _ ⟨by positivity, (mem k).2⟩)
  · intro x y hxy
    show (K : ℝ) * tb (((x : ℕ) : ℝ) / K) ≤ (K : ℝ) * tb (((y : ℕ) : ℝ) / K)
    apply mul_le_mul_of_nonneg_left _ hKpos.le
    apply htm (mem x) (mem y)
    apply div_le_div_of_nonneg_right _ hKpos.le
    exact_mod_cast hxy
  · intro k
    show pb0 (((k : ℕ) : ℝ) / K) ≤ pb1 (((k : ℕ) : ℝ) / K)
    by_cases hk : k = Fin.last K
    · subst hk; rw [lastv, h10, h11]
    · exact (hp _ (lt1 k hk)).2.1.le
  · refine ⟨0, ?_⟩
    show pb0 (((0 : Fin (K + 1)) : ℕ) / K) < pb1 (((0 : Fin (K + 1)) : ℕ) / K)
    simp only [Fin.val_zero, Nat.cast_zero, zero_div]
    exact (hp 0 ⟨le_refl 0, zero_lt_one⟩).2.1

theorem db_le1 {x y t b : ℝ} (h : x * t = b * y) (hy : y ≤ x) (hx : 0 < x) (hb : 0 ≤ b) :
    t ≤ b := by
  have : x * t ≤ x * b := by rw [h]; nlinarith
  exact le_of_mul_le_mul_left this hx

theorem db_le2 {x y t b : ℝ} (h : x * t = b * y) (hx : x ≤ y) (hy : 0 < y) (ht : 0 ≤ t) :
    b ≤ t := by
  have : y * b ≤ y * t := by nlinarith
  exact le_of_mul_le_mul_left this hy

end T53p

namespace T53p

theorem key_lemma (lb a G δ s1 s2 : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb) (hG : 0 < G)
    (huc1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |lb * pb0 u - lb * pb0 v| < G / 4)
    (huc2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |tb u - tb v| < G / 4)
    (hgap : ∀ s ∈ Set.Icc 0 s2, G ≤ lb * a * (pb1 s - pb0 s))
    (hT : 0 < tb 1) (htm : MonotoneOn tb (Set.Icc 0 1)) (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s)
    (m K k1 j L : ℕ) (hKpos : (0 : ℝ) < K) (hmδ : 1 / (m : ℝ) < δ) (hmpos : (0 : ℝ) < m)
    (hm2 : 1 / (m : ℝ) ≤ s2 - s1) (hB : ((k1 + 1 : ℕ) : ℝ) / K < s1) (hj1 : k1 + 1 ≤ j)
    (hj2 : j < k1 + 1 + L) (hkL : k1 + 1 + L < K) (hLK : (L : ℝ) / K ≤ 1 / m)
    (hii : tb (((k1 + 1 : ℕ) : ℝ) / K) ≤ lb * pb0 ((k1 : ℝ) / K)) :
    (1 + G / (2 * tb 1)) * tb (((j + 1 : ℕ) : ℝ) / K) ≤
      lb * ((1 - a) * pb0 ((j : ℝ) / K) + a * pb1 ((j : ℝ) / K)) := by
  have hδpos : 0 < δ := lt_of_le_of_lt (by positivity) hmδ
  have memI : ∀ i : ℕ, i ≤ K → (i : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, by rw [div_le_one hKpos]; exact_mod_cast hi⟩
  have hjr : ((k1 : ℝ) + 1) ≤ j := by exact_mod_cast hj1
  have hjr2 : (j : ℝ) + 1 ≤ k1 + 1 + L := by exact_mod_cast (show j + 1 ≤ k1 + 1 + L by omega)
  have hkLr : (k1 : ℝ) + 1 + L ≤ K := by exact_mod_cast hkL.le
  -- normalized quantities
  set x := (k1 : ℝ) / K with hx
  set y := (j : ℝ) / K with hy
  set e := 1 / (K : ℝ) with he
  have hepos : 0 < e := by positivity
  have hxe : ((k1 + 1 : ℕ) : ℝ) / K = x + e := by rw [hx, he]; push_cast; ring
  have hye : ((j + 1 : ℕ) : ℝ) / K = y + e := by rw [hy, he]; push_cast; ring
  have hxy : x + e ≤ y := by
    rw [hx, he, hy, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hKpos.le
  have hyx : y - x ≤ 1 / m := by
    refine le_trans ?_ hLK
    rw [hx, hy, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hKpos.le
  rw [hxe] at hB hii
  rw [hye]
  have hx0 : 0 ≤ x := by positivity
  have mx : x ∈ Set.Icc (0 : ℝ) 1 := memI k1 (by omega)
  have mxe : x + e ∈ Set.Icc (0 : ℝ) 1 := by rw [← hxe]; exact memI _ (by omega)
  have my : y ∈ Set.Icc (0 : ℝ) 1 := memI j (by omega)
  have mye : y + e ∈ Set.Icc (0 : ℝ) 1 := by rw [← hye]; exact memI _ (by omega)
  have u1 := huc2 (y + e) mye (x + e) mxe (by rw [abs_lt]; constructor <;> linarith)
  have u2 := huc1 x mx y my (by rw [abs_lt]; constructor <;> linarith)
  have hg := hgap y ⟨my.1, by linarith⟩
  rw [abs_lt] at u1 u2
  have tp : 0 < tb (y + e) := ht _ ⟨by linarith, mye.2⟩
  have tl : tb (y + e) ≤ tb 1 := htm mye ⟨zero_le_one, le_refl 1⟩ mye.2
  have h4 : G / (2 * tb 1) * tb (y + e) ≤ G / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5 : lb * ((1 - a) * pb0 y + a * pb1 y) = lb * pb0 y + lb * a * (pb1 y - pb0 y) := by ring
  rw [h5, add_mul, one_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem main_bound (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb)
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (hd0 : StrictAntiOn pb0 (Set.Icc 0 1)) (hd1 : StrictAntiOn pb1 (Set.Icc 0 1))
    (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s) (htm : MonotoneOn tb (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (h11 : pb1 1 = 0) (ht0 : tb 0 = 0)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (s0 s1' s1 s2 G δ : ℝ) (hs0 : 0 < s0) (hs0' : s0 ≤ 1 / 4)
    (hE1 : tb (2 * s0) < lb * pb0 (1 / 2))
    (hs1' : 1 / 2 < s1') (hs1lt : s1' < s1) (hs1 : s1 < s2) (hs2 : s2 < 1)
    (hE2 : lb * pb0 s1' < tb (1 / 2))
    (hG : 0 < G) (hgap : ∀ s ∈ Set.Icc 0 s2, G ≤ lb * a * (pb1 s - pb0 s))
    (huc1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |lb * pb0 u - lb * pb0 v| < G / 4)
    (huc2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |tb u - tb v| < G / 4)
    (m : ℕ) (hm : 1 ≤ m) (hmδ : 1 / (m : ℝ) < δ) (hm2 : 1 / (m : ℝ) ≤ s2 - s1)
    (K : ℕ) (hK1 : 1 ≤ K) (hKs0 : 1 / (K : ℝ) ≤ s0) (hKs1 : 1 / (K : ℝ) ≤ s1 - s1') :
    pb0 s1 ^ 3 * (1 - pb0 0) ^ 2 * (tb s0 / (lb + tb 1)) *
      ((1 + G / (2 * tb 1)) ^ (K / m) / ((K : ℝ) + 1) ^ 2) ≤
      (scaledPlatform K lb pb0 pb1 tb).sigmaUB a := by
  obtain ⟨hV, -⟩ := scaled_valid lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 K hK1
  set P := scaledPlatform K lb pb0 pb1 tb with hPdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have vp0 : ∀ j, j ≤ K → P.p0 (stateOf K j) = pb0 (j / K) := fun j hj => by
    show pb0 (((stateOf K j : ℕ) : ℝ) / K) = _; rw [cast_stateOf K j hj]
  have vp1 : ∀ j, j ≤ K → P.p1 (stateOf K j) = pb1 (j / K) := fun j hj => by
    show pb1 (((stateOf K j : ℕ) : ℝ) / K) = _; rw [cast_stateOf K j hj]
  have vtau : ∀ j, j ≤ K → P.tau (stateOf K j) = K * tb (j / K) := fun j hj => by
    show (K : ℝ) * tb (((stateOf K j : ℕ) : ℝ) / K) = _; rw [cast_stateOf K j hj]
  have vlam : P.lam = K * lb := rfl
  have vqa : ∀ j, j ≤ K → P.qa a (stateOf K j) = (1 - a) * pb0 (j / K) + a * pb1 (j / K) :=
    fun j hj => by unfold Platform.qa; rw [vp0 j hj, vp1 j hj]
  have hfin : ∀ x : Fin (K + 1), x = stateOf K x := fun x => Fin.ext (by simp [stateOf]; omega)
  have memI : ∀ j : ℕ, j ≤ K → (j : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, by rw [div_le_one hKpos]; exact_mod_cast hj⟩
  have memIco : ∀ j : ℕ, j < K → (j : ℝ) / K ∈ Set.Ico (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, by rw [div_lt_one hKpos]; exact_mod_cast hj⟩
  have tpos : ∀ x : Fin (K + 1), x ≠ 0 → 0 < P.tau x := hV.2.2.2.2.2.1
  have hb0 : ∀ x : Fin (K + 1), (x : ℕ) < K → 0 < P.lam * P.p false x := by
    intro x hx
    show 0 < P.lam * pb0 (((x : ℕ) : ℝ) / K)
    rw [vlam]
    exact mul_pos (mul_pos hKpos hlb) (hp _ (memIco x hx)).1
  have hba : ∀ x : Fin (K + 1), (x : ℕ) < K → 0 < P.lam * P.qa a x := by
    intro x hx
    show 0 < P.lam * ((1 - a) * pb0 (((x : ℕ) : ℝ) / K) + a * pb1 (((x : ℕ) : ℝ) / K))
    have h := hp _ (memIco x hx)
    have : 0 < (1 - a) * pb0 (((x : ℕ) : ℝ) / K) + a * pb1 (((x : ℕ) : ℝ) / K) := by
      have := h.1; have := h.2.1; nlinarith
    rw [vlam]
    positivity
  obtain ⟨π0pos, π0sum, π0db⟩ := bd_ctmcStationary_spec _ _ hb0 tpos
  obtain ⟨πapos, πasum, πadb⟩ := bd_ctmcStationary_spec _ _ hba tpos
  replace π0pos : ∀ x, 0 < P.piZ false x := π0pos
  replace π0sum : ∑ x, P.piZ false x = 1 := π0sum
  replace πapos : ∀ x, 0 < P.piA a x := πapos
  replace πasum : ∑ x, P.piA a x = 1 := πasum
  set π0 := P.piZ false with hπ0
  set πa := P.piA a with hπa
  have succE : ∀ j (hj : j < K), (⟨j, hj⟩ : Fin K).succ = stateOf K (j + 1) := fun j hj =>
    Fin.ext (by simp [stateOf]; omega)
  have castE : ∀ j (hj : j < K), (⟨j, hj⟩ : Fin K).castSucc = stateOf K j := fun j hj =>
    Fin.ext (by simp [stateOf]; omega)
  have db0 : ∀ j, j < K → π0 (stateOf K (j + 1)) * (K * tb ((j + 1 : ℕ) / K)) =
      K * lb * pb0 (j / K) * π0 (stateOf K j) := by
    intro j hj
    have h := π0db ⟨j, hj⟩
    rw [succE j hj, castE j hj] at h
    have h' : π0 (stateOf K (j + 1)) * P.tau (stateOf K (j + 1)) =
        P.lam * P.p0 (stateOf K j) * π0 (stateOf K j) := h
    rwa [vtau _ (by omega), vp0 _ hj.le, vlam] at h'
  have dba : ∀ j, j < K → πa (stateOf K (j + 1)) * (K * tb ((j + 1 : ℕ) / K)) =
      K * lb * ((1 - a) * pb0 (j / K) + a * pb1 (j / K)) * πa (stateOf K j) := by
    intro j hj
    have h := πadb ⟨j, hj⟩
    rw [succE j hj, castE j hj] at h
    have h' : πa (stateOf K (j + 1)) * P.tau (stateOf K (j + 1)) =
        P.lam * P.qa a (stateOf K j) * πa (stateOf K j) := h
    rwa [vtau _ (by omega), vqa _ hj.le, vlam] at h'
  have πale1 : ∀ x, πa x ≤ 1 := fun x => by
    rw [← πasum]
    exact Finset.single_le_sum (fun y _ => (πapos y).le) (Finset.mem_univ x)
  -- argmax of π0
  obtain ⟨kf, -, hkmax⟩ := Finset.exists_max_image Finset.univ π0 Finset.univ_nonempty
  have hkK : (kf : ℕ) ≤ K := Nat.lt_succ_iff.mp kf.2
  set k : ℕ := (kf : ℕ) with hkdef
  have hkf : kf = stateOf K k := hfin kf
  have hmax : ∀ j, j ≤ K → π0 (stateOf K j) ≤ π0 (stateOf K k) := fun j _ =>
    hkf ▸ hkmax _ (Finset.mem_univ _)
  have hπk : 1 / ((K : ℝ) + 1) ≤ π0 (stateOf K k) := by
    have : ∑ x, π0 x ≤ ∑ _x : Fin (K + 1), π0 kf :=
      Finset.sum_le_sum (fun x _ => hkmax x (Finset.mem_univ x))
    rw [π0sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [div_le_iff₀ (by positivity), ← hkf]; push_cast at this; linarith
  have tbpos : ∀ j, 1 ≤ j → j ≤ K → 0 < tb (j / K) := by
    intro j h1 h2
    have : (1 : ℝ) ≤ j := by exact_mod_cast h1
    exact ht _ ⟨by positivity, (memI j h2).2⟩
  have hT : 0 < tb 1 := ht 1 ⟨one_pos, le_refl 1⟩
  have tble : ∀ j, j ≤ K → tb (j / K) ≤ tb 1 := fun j hj =>
    htm (memI j hj) ⟨zero_le_one, le_refl 1⟩ (memI j hj).2
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- (A) s0 < k/K
  have hA : s0 < (k : ℝ) / K := by
    by_contra hcon
    push Not at hcon
    have hkK' : k < K := by
      by_contra h'; have : k = K := by omega
      rw [this, div_self hKpos.ne'] at hcon; linarith
    have h1 := db_le2 (db0 k hkK') (hmax (k + 1) (by omega)) (π0pos _)
      (mul_nonneg hKpos.le (le_of_lt (tbpos (k + 1) (by omega) (by omega))))
    have e : ((k + 1 : ℕ) : ℝ) / K = (k : ℝ) / K + 1 / K := by push_cast; ring
    rw [e] at h1
    have h2 : pb0 (1 / 2) ≤ pb0 ((k : ℝ) / K) :=
      hd0.antitoneOn (memI k hkK'.le) hhalf (by linarith)
    have h3 : tb ((k : ℝ) / K + 1 / K) ≤ tb (2 * s0) :=
      htm ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have : K * lb * pb0 (1 / 2) ≤ K * tb (2 * s0) := by
      calc K * lb * pb0 (1 / 2) ≤ K * lb * pb0 ((k : ℝ) / K) := by gcongr
        _ ≤ K * tb ((k : ℝ) / K + 1 / K) := h1
        _ ≤ K * tb (2 * s0) := by gcongr
    have : lb * pb0 (1 / 2) ≤ tb (2 * s0) := by
      have := le_of_mul_le_mul_left (by linarith [this] : (K:ℝ) * (lb * pb0 (1 / 2)) ≤ K * tb (2 * s0)) hKpos
      exact this
    linarith
  have hk1 : 1 ≤ k := by
    by_contra h; have : k = 0 := by omega
    rw [this] at hA; simp at hA; linarith
  obtain ⟨k1, hk1e⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  -- (ii) at the argmax
  have hii : tb ((k : ℝ) / K) ≤ lb * pb0 ((k1 : ℝ) / K) := by
    have h := db0 k1 (by omega)
    rw [← hk1e] at h
    have := db_le1 h (hmax k1 (by omega)) (π0pos _)
      (mul_nonneg (mul_nonneg hKpos.le hlb.le) (hp _ (memIco k1 (by omega))).1.le)
    have : (K : ℝ) * tb ((k : ℝ) / K) ≤ K * (lb * pb0 ((k1 : ℝ) / K)) := by
      rw [← mul_assoc]; simpa using this
    exact le_of_mul_le_mul_left this hKpos
  have hk1K : (k1 : ℝ) / K = (k : ℝ) / K - 1 / K := by rw [hk1e]; push_cast; ring
  -- (B) k/K < s1
  have hB : (k : ℝ) / K < s1 := by
    by_contra hcon
    push Not at hcon
    have h2 : tb (1 / 2) ≤ tb ((k : ℝ) / K) := htm hhalf (memI k hkK) (by linarith)
    have h3 : pb0 ((k1 : ℝ) / K) ≤ pb0 s1' :=
      hd0.antitoneOn ⟨by linarith, by linarith⟩ (memI k1 (by omega)) (by rw [hk1K]; linarith)
    have : lb * pb0 ((k1 : ℝ) / K) ≤ lb * pb0 s1' := mul_le_mul_of_nonneg_left h3 hlb.le
    linarith
  -- decay of πa over L = K / m steps
  set L : ℕ := K / m with hL
  have hLK : (L : ℝ) / K ≤ 1 / m := by
    have : (L : ℝ) ≤ (K : ℝ) / m := Nat.cast_div_le
    rw [div_le_iff₀ hKpos]
    calc (L : ℝ) ≤ (K : ℝ) / m := this
      _ = 1 / m * K := by ring
  have hkL : k + L < K := by
    have : ((k + L : ℕ) : ℝ) / K < 1 := by
      push_cast; rw [add_div]; linarith
    rw [div_lt_one hKpos] at this; exact_mod_cast this
  set c : ℝ := 1 + G / (2 * tb 1) with hc
  have hδpos : 0 < δ := lt_of_le_of_lt (by positivity) hmδ
  have step : ∀ j, k ≤ j → j < k + L → c * πa (stateOf K j) ≤ πa (stateOf K (j + 1)) := by
    intro j hj1 hj2
    have hjK : j + 1 ≤ K := by omega
    have key := key_lemma lb a G δ s1 s2 pb0 pb1 tb hlb hG huc1 huc2 hgap hT htm ht m K k1 j L
      hKpos hmδ hmpos hm2 (by rw [← hk1e]; exact hB) (by omega) (by omega) (by omega) hLK
      (by rw [← hk1e]; exact hii)
    have h := dba j (by omega)
    have hpj := πapos (stateOf K j)
    have tp := tbpos (j + 1) (by omega) hjK
    have : K * tb (((j + 1 : ℕ) : ℝ) / K) * (c * πa (stateOf K j)) ≤
        K * tb (((j + 1 : ℕ) : ℝ) / K) * πa (stateOf K (j + 1)) := by
      calc K * tb (((j + 1 : ℕ) : ℝ) / K) * (c * πa (stateOf K j))
          = K * (c * tb (((j + 1 : ℕ) : ℝ) / K)) * πa (stateOf K j) := by ring
        _ ≤ K * (lb * ((1 - a) * pb0 (j / K) + a * pb1 (j / K))) * πa (stateOf K j) := by
          gcongr
        _ = K * tb (((j + 1 : ℕ) : ℝ) / K) * πa (stateOf K (j + 1)) := by
          linear_combination (-1 : ℝ) * h
    exact le_of_mul_le_mul_left this (by positivity)
  have iter : ∀ i, i ≤ L → c ^ i * πa (stateOf K k) ≤ πa (stateOf K (k + i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hc1 : 0 ≤ c := by rw [hc]; positivity
      calc c ^ (i + 1) * πa (stateOf K k) = c * (c ^ i * πa (stateOf K k)) := by ring
        _ ≤ c * πa (stateOf K (k + i)) := mul_le_mul_of_nonneg_left (ih (by omega)) hc1
        _ ≤ πa (stateOf K (k + i + 1)) := step (k + i) (by omega) (by omega)
        _ = πa (stateOf K (k + (i + 1))) := by rw [add_assoc]
  have hdecay : c ^ L * πa (stateOf K k) ≤ 1 := le_trans (iter L le_rfl) (πale1 _)
  -- the one-term bound
  have hkK' : k < K := lt_of_le_of_lt (Nat.le_add_right k L) hkL
  have hterm := cr_sigmaUB_ge_term P hV a ha0 ha1 (stateOf K k)
    (by show min k K < K; omega)
  have eplus : stateOf K k + 1 = stateOf K (k + 1) := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by simp [stateOf]; omega)]
    simp [stateOf]; omega
  rw [eplus, vp0 k hkK, vtau (k + 1) (by omega), vlam, vqa k hkK] at hterm
  -- bounds on the factors
  have pk := hp _ (memIco k hkK')
  have hps1 : pb0 s1 ≤ pb0 ((k : ℝ) / K) :=
    hd0.antitoneOn (memI k hkK) ⟨by linarith, by linarith⟩ hB.le
  have hps1pos : 0 < pb0 s1 := (hp s1 ⟨by linarith, by linarith⟩).1
  have hqk : (1 - a) * pb0 ((k : ℝ) / K) + a * pb1 ((k : ℝ) / K) ≤ 1 := by nlinarith
  have hqkpos : 0 < (1 - a) * pb0 ((k : ℝ) / K) + a * pb1 ((k : ℝ) / K) := by nlinarith
  have hρ : P.rho false ≤ pb0 0 := by
    unfold Platform.rho
    calc ∑ x, P.piZ false x * P.p false x ≤ ∑ x, P.piZ false x * pb0 0 := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (π0pos x).le
          show pb0 (((x : ℕ) : ℝ) / K) ≤ pb0 0
          exact hd0.antitoneOn ⟨le_refl 0, zero_le_one⟩ (memI _ (Nat.lt_succ_iff.mp x.2))
            (by positivity)
      _ = pb0 0 := by rw [← Finset.sum_mul, π0sum, one_mul]
  have hp00 : pb0 0 < 1 := by have := hp 0 ⟨le_refl 0, zero_lt_one⟩; linarith
  have hρ1 : 0 < 1 - pb0 0 := by linarith
  have hτk : tb s0 / (lb + tb 1) ≤
      (K : ℝ) * tb (((k + 1 : ℕ) : ℝ) / K) / (K * lb + K * tb (((k + 1 : ℕ) : ℝ) / K)) := by
    have e : (K : ℝ) * tb (((k + 1 : ℕ) : ℝ) / K) / (K * lb + K * tb (((k + 1 : ℕ) : ℝ) / K)) =
        tb (((k + 1 : ℕ) : ℝ) / K) / (lb + tb (((k + 1 : ℕ) : ℝ) / K)) := by
      rw [← mul_add, mul_div_mul_left _ _ hKpos.ne']
    rw [e]
    have hpos' := tbpos (k + 1) (by omega) (by omega)
    have hm1 : tb s0 ≤ tb (((k + 1 : ℕ) : ℝ) / K) := htm ⟨hs0.le, by linarith⟩ (memI _ (by omega))
      (by push_cast; rw [add_div]; have : (0:ℝ) ≤ 1 / K := by positivity
          linarith)
    have hm2 := tble (k + 1) (by omega)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [ht s0 ⟨hs0, by linarith⟩]
  set πk := π0 (stateOf K k) with hπkdef
  set ak := πa (stateOf K k) with hakdef
  set pk0 := pb0 ((k : ℝ) / K)
  set qk := (1 - a) * pb0 ((k : ℝ) / K) + a * pb1 ((k : ℝ) / K)
  have hakpos : 0 < ak := πapos _
  have hπkpos : 0 < πk := π0pos _
  have hcpos : 0 < c ^ L := by rw [hc]; positivity
  have hinv : c ^ L ≤ 1 / (ak * qk) := by
    rw [le_div_iff₀ (by positivity)]
    calc c ^ L * (ak * qk) ≤ c ^ L * (ak * 1) := by gcongr
      _ = c ^ L * ak := by ring
      _ ≤ 1 := hdecay
  have hsq : (1 / ((K : ℝ) + 1) * pb0 s1) ^ 2 ≤ (πk * pk0) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul hπk hps1 hps1pos.le hπkpos.le
  have hA1 : (1 / ((K : ℝ) + 1) * pb0 s1) ^ 2 * c ^ L ≤ (πk * pk0) ^ 2 / (ak * qk) := by
    rw [div_eq_mul_one_div ((πk * pk0) ^ 2)]
    exact mul_le_mul hsq hinv hcpos.le (by positivity)
  have hA2 : (1 - pb0 0) ^ 2 ≤ (1 - P.rho false) ^ 2 :=
    pow_le_pow_left₀ hρ1.le (by linarith) 2
  have hA3 : pb0 s1 * (tb s0 / (lb + tb 1)) ≤
      pk0 * ((K : ℝ) * tb (((k + 1 : ℕ) : ℝ) / K) / (K * lb + K * tb (((k + 1 : ℕ) : ℝ) / K))) :=
    mul_le_mul hps1 hτk (div_nonneg (ht s0 ⟨hs0, by linarith⟩).le (by linarith)) (by linarith)
  have hA0 : (1 : ℝ) ≤ 1 / (1 - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hts0 : 0 ≤ tb s0 / (lb + tb 1) := div_nonneg (ht s0 ⟨hs0, by linarith⟩).le (by linarith)
  calc pb0 s1 ^ 3 * (1 - pb0 0) ^ 2 * (tb s0 / (lb + tb 1)) * (c ^ L / ((K : ℝ) + 1) ^ 2)
      = 1 * ((1 / ((K : ℝ) + 1) * pb0 s1) ^ 2 * c ^ L) * (1 - pb0 0) ^ 2 *
          (pb0 s1 * (tb s0 / (lb + tb 1))) := by field_simp
    _ ≤ 1 / (1 - a) * ((πk * pk0) ^ 2 / (ak * qk)) * (1 - P.rho false) ^ 2 *
          (pk0 * ((K : ℝ) * tb (((k + 1 : ℕ) : ℝ) / K) /
            (K * lb + K * tb (((k + 1 : ℕ) : ℝ) / K)))) := by
        gcongr
    _ ≤ P.sigmaUB a := hterm

end T53p

namespace T53p

theorem sigma_pos (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb)
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (hd0 : StrictAntiOn pb0 (Set.Icc 0 1)) (hd1 : StrictAntiOn pb1 (Set.Icc 0 1))
    (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s) (htm : MonotoneOn tb (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (h11 : pb1 1 = 0) (ht0 : tb 0 = 0)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (K : ℕ) (hK1 : 1 ≤ K) :
    0 < (scaledPlatform K lb pb0 pb1 tb).sigmaUB a := by
  obtain ⟨hV, -⟩ := scaled_valid lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 K hK1
  set P := scaledPlatform K lb pb0 pb1 tb with hPdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have memI : ∀ x : Fin (K + 1), (((x : ℕ) : ℝ) / K) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨by positivity, by rw [div_le_one hKpos]; exact_mod_cast Nat.lt_succ_iff.mp x.2⟩
  have memIco : ∀ x : Fin (K + 1), (x : ℕ) < K → (((x : ℕ) : ℝ) / K) ∈ Set.Ico (0 : ℝ) 1 :=
    fun x hx => ⟨by positivity, by rw [div_lt_one hKpos]; exact_mod_cast hx⟩
  have tpos : ∀ x : Fin (K + 1), x ≠ 0 → 0 < P.tau x := hV.2.2.2.2.2.1
  have hb0 : ∀ x : Fin (K + 1), (x : ℕ) < K → 0 < P.lam * P.p false x := by
    intro x hx
    show 0 < (K * lb) * pb0 (((x : ℕ) : ℝ) / K)
    exact mul_pos (mul_pos hKpos hlb) (hp _ (memIco x hx)).1
  have qpos : ∀ x : Fin (K + 1), (x : ℕ) < K → 0 < P.qa a x := by
    intro x hx
    show 0 < (1 - a) * pb0 (((x : ℕ) : ℝ) / K) + a * pb1 (((x : ℕ) : ℝ) / K)
    have h := hp _ (memIco x hx)
    have := h.1; have := h.2.1; nlinarith
  have hba : ∀ x : Fin (K + 1), (x : ℕ) < K → 0 < P.lam * P.qa a x := fun x hx =>
    mul_pos (show (0 : ℝ) < K * lb from mul_pos hKpos hlb) (qpos x hx)
  obtain ⟨π0pos, π0sum, -⟩ := bd_ctmcStationary_spec _ _ hb0 tpos
  obtain ⟨πapos, -, -⟩ := bd_ctmcStationary_spec _ _ hba tpos
  replace π0pos : ∀ x, 0 < P.piZ false x := π0pos
  replace π0sum : ∑ x, P.piZ false x = 1 := π0sum
  replace πapos : ∀ x, 0 < P.piA a x := πapos
  have hz : ((0 : Fin (K + 1)) : ℕ) < K := by simp; omega
  have hterm := cr_sigmaUB_ge_term P hV a ha0 ha1 0 hz
  have hρ : P.rho false ≤ pb0 0 := by
    unfold Platform.rho
    calc ∑ x, P.piZ false x * P.p false x ≤ ∑ x, P.piZ false x * pb0 0 := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (π0pos x).le
          show pb0 (((x : ℕ) : ℝ) / K) ≤ pb0 0
          exact hd0.antitoneOn ⟨le_refl 0, zero_le_one⟩ (memI x) (by positivity)
      _ = pb0 0 := by rw [← Finset.sum_mul, π0sum, one_mul]
  have hp00 := hp 0 ⟨le_refl 0, zero_lt_one⟩
  have h1ρ : 0 < 1 - P.rho false := by linarith
  have hp0 : 0 < P.p0 0 := by
    show 0 < pb0 ((((0 : Fin (K + 1)) : ℕ) : ℝ) / K); simpa using hp00.1
  have h01 : (0 : Fin (K + 1)) + 1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add_one_of_lt' (by simp; omega)] at this
    simp at this
  have ht1 : 0 < P.tau (0 + 1) := tpos _ h01
  have hlam : 0 < P.lam := show (0 : ℝ) < K * lb from mul_pos hKpos hlb
  have f1 : 0 < 1 / (1 - a) := by apply div_pos one_pos; linarith
  have f2 : 0 < (P.piZ false 0 * P.p0 0) ^ 2 / (P.piA a 0 * P.qa a 0) :=
    div_pos (pow_pos (mul_pos (π0pos 0) hp0) 2) (mul_pos (πapos 0) (qpos 0 hz))
  have f3 : 0 < (1 - P.rho false) ^ 2 := pow_pos h1ρ 2
  have f4 : 0 < P.p0 0 * (P.tau (0 + 1) / (P.lam + P.tau (0 + 1))) :=
    mul_pos hp0 (div_pos ht1 (by linarith))
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos f1 f2) f3) f4) hterm

end T53p

open InterferenceDecision in
theorem solution (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb)
    (hc0 : ContinuousOn pb0 (Set.Icc 0 1)) (hc1 : ContinuousOn pb1 (Set.Icc 0 1))
    (hct : ContinuousOn tb (Set.Icc 0 1))
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (hd0 : StrictAntiOn pb0 (Set.Icc 0 1)) (hd1 : StrictAntiOn pb1 (Set.Icc 0 1))
    (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s) (htm : MonotoneOn tb (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (h11 : pb1 1 = 0) (ht0 : tb 0 = 0)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ K : ℕ, 1 ≤ K →
      (scaledPlatform K lb pb0 pb1 tb).Valid ∧ (scaledPlatform K lb pb0 pb1 tb).StrictlyPositive) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 1 < γ ∧ ∀ K : ℕ, 1 ≤ K →
      C * γ ^ K ≤ (scaledPlatform K lb pb0 pb1 tb).sigmaUB a := by
  refine ⟨fun K hK => T53p.scaled_valid lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 K hK, ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp12 : 0 < lb * pb0 (1 / 2) := mul_pos hlb (hp _ hhalf).1
  obtain ⟨s0, hs0, hs0', hE1⟩ := T53p.exists_s0 lb pb0 tb hct ht0 hp12
  obtain ⟨s1', hs1', hs1'1, hE2⟩ :=
    T53p.exists_s1 lb pb0 tb hlb hc0 h10 (ht (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨s1, hs1e⟩ : ∃ s1 : ℝ, s1 = (s1' + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨s2, hs2e⟩ : ∃ s2 : ℝ, s2 = (s1 + 1) / 2 := ⟨_, rfl⟩
  have hs1lt : s1' < s1 := by rw [hs1e]; linarith
  have hs12 : s1 < s2 := by rw [hs2e, hs1e]; linarith
  have hs2 : s2 < 1 := by rw [hs2e, hs1e]; linarith
  obtain ⟨G, hG, hgap⟩ :=
    T53p.exists_gap pb0 pb1 lb a hlb ha0 hc0 hc1 hp s2 (by rw [hs2e, hs1e]; linarith) hs2
  obtain ⟨δ1, hδ1, huc1⟩ :=
    T53p.exists_uc (fun s => lb * pb0 s) (continuousOn_const.mul hc0) (G / 4) (by positivity)
  obtain ⟨δ2, hδ2, huc2⟩ := T53p.exists_uc tb hct (G / 4) (by positivity)
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = min δ1 δ2 := ⟨_, rfl⟩
  have huc1' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |lb * pb0 u - lb * pb0 v| < G / 4 := fun u hu v hv h =>
    huc1 u hu v hv (lt_of_lt_of_le h (by rw [hδe]; exact min_le_left _ _))
  have huc2' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| < δ →
      |tb u - tb v| < G / 4 := fun u hu v hv h =>
    huc2 u hu v hv (lt_of_lt_of_le h (by rw [hδe]; exact min_le_right _ _))
  have hδpos : 0 < δ := by rw [hδe]; exact lt_min hδ1 hδ2
  have hmin1 : 0 < min δ (s2 - s1) := lt_min hδpos (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / min δ (s2 - s1))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hmlt : 1 / (m : ℝ) < min δ (s2 - s1) := by
    rw [div_lt_iff₀ hmpos]; rw [div_lt_iff₀ hmin1] at hm; linarith
  have hmδ : 1 / (m : ℝ) < δ := lt_of_lt_of_le hmlt (min_le_left _ _)
  have hm2 : 1 / (m : ℝ) ≤ s2 - s1 := (lt_of_lt_of_le hmlt (min_le_right _ _)).le
  have hmin2 : 0 < min s0 (s1 - s1') := lt_min hs0 (by linarith)
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / min s0 (s1 - s1'))
  have hT : 0 < tb 1 := ht 1 ⟨one_pos, le_refl 1⟩
  obtain ⟨c, hce⟩ : ∃ c : ℝ, c = 1 + G / (2 * tb 1) := ⟨_, rfl⟩
  have hc : 1 < c := by rw [hce]; have : 0 < G / (2 * tb 1) := by positivity
                        linarith
  obtain ⟨C, hC, γ, hγ, hgrow⟩ := T53p.growth c hc m hm1
  have hs1pos : 0 < pb0 s1 := (hp s1 ⟨by linarith, by linarith⟩).1
  have hp00 : pb0 0 < 1 := by have := hp 0 ⟨le_refl 0, zero_lt_one⟩; linarith
  have hts0 : 0 < tb s0 / (lb + tb 1) := div_pos (ht s0 ⟨hs0, by linarith⟩) (by linarith)
  set A : ℝ := pb0 s1 ^ 3 * (1 - pb0 0) ^ 2 * (tb s0 / (lb + tb 1)) with hA
  have hApos : 0 < A := by
    have : 0 < 1 - pb0 0 := by linarith
    positivity
  have hev : ∀ K, max K0 1 ≤ K → (A * C) * γ ^ K ≤ (scaledPlatform K lb pb0 pb1 tb).sigmaUB a := by
    intro K hK
    have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hKK0 : K0 ≤ K := le_trans (le_max_left _ _) hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hK0r : (K0 : ℝ) ≤ K := by exact_mod_cast hKK0
    have hinv : 1 / (K : ℝ) < min s0 (s1 - s1') := by
      rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hmin2] at hK0; nlinarith
    have hmb := T53p.main_bound lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 a ha0 ha1
      s0 s1' s1 s2 G δ hs0 hs0' hE1 hs1' hs1lt hs12 hs2 hE2 hG hgap huc1' huc2' m hm1 hmδ hm2
      K hK1 (lt_of_lt_of_le hinv (min_le_left _ _)).le (lt_of_lt_of_le hinv (min_le_right _ _)).le
    rw [← hce] at hmb
    calc A * C * γ ^ K = A * (C * γ ^ K) := by ring
      _ ≤ A * (c ^ (K / m) / ((K : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (hgrow K) hApos.le
      _ ≤ _ := hmb
  exact ⟨_, (T53p.ev_to_all (fun K => (scaledPlatform K lb pb0 pb1 tb).sigmaUB a) γ (by linarith)
      (fun K hK => T53p.sigma_pos lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 a ha0 ha1 K hK)
      (max K0 1) (A * C) (mul_pos hApos hC) hev).choose_spec.1, γ, hγ,
    (T53p.ev_to_all (fun K => (scaledPlatform K lb pb0 pb1 tb).sigmaUB a) γ (by linarith)
      (fun K hK => T53p.sigma_pos lb pb0 pb1 tb hlb hp hd0 hd1 ht htm h10 h11 ht0 a ha0 ha1 K hK)
      (max K0 1) (A * C) (mul_pos hApos hC) hev).choose_spec.2⟩
