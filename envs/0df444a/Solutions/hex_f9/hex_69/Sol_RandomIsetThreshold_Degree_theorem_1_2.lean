-- Prove2me | solution 1 for RandomIsetThreshold.Degree.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:37.612849+00:00
-- url     : https://prove2.me/submissions/87672ed1-f901-403a-8059-bbc99e69ffd0

import Mathlib
import Theorems.hex_e5.hex_a3.Thm_RandomIsetThreshold_Degree_theorem_1_5
import Theorems.hex_53.hex_0b.Thm_RandomIsetThreshold_Degree_claim_A_1
import Theorems.hex_59.hex_d9.Thm_RandomIsetThreshold_Degree_claim_A_2
import Theorems.hex_ea.hex_9b.Thm_RandomIsetThreshold_Degree_theorem_2_1
import Theorems.hex_2e.hex_58.Thm_RandomIsetThreshold_Degree_lemma_2_2
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7

open MeasureTheory
open scoped ENNReal BigOperators
universe u_theorem_1_2

namespace RandomIsetThreshold.Degree
namespace RootAux

lemma getD_max_le (s : Finset ℕ) (n : ℕ) (h : ∀ a ∈ s, a ≤ n) : s.max.getD 0 ≤ n := by
  cases hs : s.max with
  | bot => exact Nat.zero_le _
  | coe a => exact h a (Finset.mem_of_max hs)

lemma indep_le {n r : ℕ} (G : Cube n r) : independenceNumber G ≤ n := by
  classical
  unfold independenceNumber
  apply getD_max_le
  intro a ha
  obtain ⟨I, -, rfl⟩ := Finset.mem_image.1 ha
  simpa using Finset.card_le_univ I

lemma regime_mono {n r : ℕ} {p : unitInterval} {d d' ξ ξ' : ℝ} (hn : 1 ≤ n)
    (h : Regime n r p d ξ) (hd : d' ≤ d) (hξ : ξ ≤ ξ') : Regime n r p d' ξ' := by
  obtain ⟨h1, h2⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by positivity
  refine ⟨le_trans (div_le_div_of_nonneg_right hd hpow.le) h1, le_trans h2 ?_⟩
  have : Real.rpow (n : ℝ) (-ξ') ≤ Real.rpow (n : ℝ) (-ξ) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  linarith

lemma regime_p {n r : ℕ} {p : unitInterval} {d ξ : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    (h : Regime n r p d ξ) : 0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  obtain ⟨h1, h2⟩ := h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by positivity
  have hr : (0 : ℝ) < Real.rpow (n : ℝ) (-ξ) := Real.rpow_pos_of_pos hn' _
  exact ⟨lt_of_lt_of_le (div_pos hd hpow) h1, by linarith⟩

lemma degreeLE_mono {n r : ℕ} {f : Cube n r → Vector n} {D D' : ℝ}
    (h : DegreeLE f D) (hD : D ≤ D') : DegreeLE f D' := fun v =>
  let ⟨q, hq, he⟩ := h v
  ⟨q, hq.trans hD, he⟩

lemma success_mono_gamma {n r : ℕ} {ε γ γ' : ℝ} {p : unitInterval} {G : Cube n r}
    {x : Vector n} (hγ : γ ≤ γ') (h : Success ε γ p G x) : Success ε γ' p G x := by
  obtain ⟨I, hI, hc, hcl⟩ := h
  refine ⟨I, hI, hc, ?_⟩
  unfold Close at *
  exact le_trans hcl (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))

lemma rootFactor_ge_one (r : ℕ) (hr : 2 ≤ r) : 1 ≤ rootFactor r := by
  unfold rootFactor
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h2 : (0 : ℝ) ≤ 1 / ((r : ℝ) - 1) := by
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    apply div_nonneg <;> linarith
  exact Real.one_le_rpow h1 h2

lemma rootFactor_le_two (r : ℕ) (hr : 2 ≤ r) : rootFactor r ≤ 2 := by
  unfold rootFactor
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hpos : (0 : ℝ) ≤ r := by linarith
  set x := Real.rpow (r : ℝ) (1 / ((r : ℝ) - 1)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hpos _
  -- x ^ (r - 1) = r
  have hxpow : x ^ (r - 1) = (r : ℝ) := by
    rw [hx, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    have : (1 / ((r : ℝ) - 1)) * ((r - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      push_cast
      have hne : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [this, Real.rpow_one]
  by_contra hcon
  push Not at hcon
  have h2pow : (2 : ℝ) ^ (r - 1) < x ^ (r - 1) :=
    pow_lt_pow_left₀ hcon (by norm_num) (by omega)
  have hle : (r : ℝ) ≤ 2 ^ (r - 1) := by
    have : r ≤ 2 ^ (r - 1) := by
      have h := Nat.lt_two_pow_self (n := r - 1)
      omega
    exact_mod_cast this
  linarith

lemma three_pow_le (r : ℕ) : (3 : ℝ) ^ r ≤ 14 * (r.factorial : ℝ) := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num [Nat.factorial]
    · rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hk' : (3 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hf : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
      nlinarith

lemma choose_le (k r : ℕ) (L : ℝ) (hL : 0 ≤ L) (hk : (k : ℝ) ≤ 3 * L) :
    (k.choose r : ℝ) ≤ 14 * L ^ r := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) r k
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2 : (k : ℝ) ^ r ≤ (3 * L) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hk r
  have h3 := three_pow_le r
  calc (k.choose r : ℝ) ≤ (k : ℝ) ^ r / r.factorial := h1
    _ ≤ (3 * L) ^ r / r.factorial := by gcongr
    _ = 3 ^ r * L ^ r / r.factorial := by rw [mul_pow]
    _ ≤ 14 * L ^ r := by
      rw [div_le_iff₀ hf]
      have : 0 ≤ L ^ r := pow_nonneg hL r
      nlinarith

lemma L_facts (r L gap0 e : ℝ) (he : 1 ≤ e) (hr : 2 ≤ r) (hL : 4 * e * r ≤ L)
    (hg : 4 * e * r ≤ gap0 / 2 * L) : 1 ≤ L ∧ r ≤ L ∧ 1 ≤ gap0 / 2 * L := by
  have h1 : r ≤ 4 * e * r := by nlinarith
  refine ⟨by linarith, by linarith, by linarith⟩

lemma k_facts (ε L gap0 η rF k r : ℝ) (hL1 : 1 ≤ L) (hrL : r ≤ L) (hgapL : 1 ≤ gap0 / 2 * L)
    (hgapη : 1 + ε + gap0 / 2 ≤ (1 - η) * rF) (hk1 : (1 + ε) * L ≤ k)
    (hk2 : k < (1 + ε) * L + 1) (hε2 : 1 + ε ≤ 2) (hε : 0 < ε) :
    k ≤ 3 * L ∧ r ≤ k ∧ k ≤ (1 - η) * rF * L := by
  have hL0 : 0 ≤ L := by linarith
  have a1 : (1 + ε) * L ≤ 2 * L := mul_le_mul_of_nonneg_right hε2 hL0
  have a2 : L ≤ (1 + ε) * L := by nlinarith
  have a3 : (1 + ε + gap0 / 2) * L ≤ (1 - η) * rF * L := mul_le_mul_of_nonneg_right hgapη hL0
  refine ⟨by linarith, by linarith, by nlinarith⟩

end RootAux
end RandomIsetThreshold.Degree

set_option maxHeartbeats 4000000 in
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.RootAux in
theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε < rootFactor r - 1) :
    ∃ d γ₀ : ℝ, 0 < d ∧ 0 < γ₀ ∧
      ∀ δ : ℝ, 0 < δ ∧ δ < 1 / 2 →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ lam : ℝ, 3 ≤ lam → ∃ c : ℝ, 0 < c ∧
      ∀ γ : ℝ, 0 < γ ∧ γ ≤ γ₀ →
      let C := 56 / (γ * δ)
      ∀ n : ℕ, n₀ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ D : ℝ, 0 < D →
      let L := scale n r p
      (D ≤ c * (p : ℝ) * L ^ r →
        ∀ (Ω : Type u_theorem_1_2) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (f : Cube n r → Ω → Vector n), SeedMeasurable f → RandomDegreeLE μ f D →
          normMoment p μ f ≤ ENNReal.ofReal (lam * L) → successProbability p μ f ε γ ≤ δ) ∧
      (C * (p : ℝ) * L ^ r ≤ D →
        ∃ f : Cube n r → Vector n,
          DegreeLE f (C * (p : ℝ) * L ^ r) ∧ C * (p : ℝ) * L ^ r ≤ D ∧
          detNormMoment p f ≤ ENNReal.ofReal (⌈(1 + ε) * L⌉₊ : ℝ) ∧
          (⌈(1 + ε) * L⌉₊ : ℝ) ≤ 3 * L ∧ 3 * L ≤ lam * L ∧
          1 - δ ≤ detSuccessProbability p f ε γ) := by
  have hrF1 := rootFactor_ge_one r hr
  have hrF2 := rootFactor_le_two r hr
  set gap0 := rootFactor r - 1 - ε with hgap0
  have hgap0pos : 0 < gap0 := by linarith [hε.2]
  set η : ℝ := min (1 / 2) (gap0 / (2 * rootFactor r)) with hη_def
  have hηpos : 0 < η := lt_min (by norm_num) (div_pos hgap0pos (by linarith))
  have hηle : η ≤ 1 / 2 := min_le_left _ _
  have hηrF : η * rootFactor r ≤ gap0 / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (gap0 / (2 * rootFactor r))
    have hrFpos : 0 < rootFactor r := by linarith
    calc η * rootFactor r ≤ gap0 / (2 * rootFactor r) * rootFactor r :=
          mul_le_mul_of_nonneg_right h hrFpos.le
      _ = gap0 / 2 := by field_simp
  have hgapη : (1 + ε) + gap0 / 2 ≤ (1 - η) * rootFactor r := by
    nlinarith
  obtain ⟨d₁, ξ₁, hd₁, hξ₁, err, herr0, herrT, H22⟩ := lemma_2_2 r hr η ⟨hηpos, hηle⟩
  obtain ⟨d₂, γT, hd₂, hγT, H15⟩ := theorem_1_5 r hr ε hε.1
  obtain ⟨d₃, hd₃, ξ₃, hξ₃, n₃, hn₃, H47⟩ := claim_4_7 r hr (gap0 / 2) (by linarith)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  refine ⟨max d₁ (max d₂ d₃), γT, lt_of_lt_of_le hd₁ (le_max_left _ _), hγT, ?_⟩
  intro δ hδ
  obtain ⟨ξ₂, hξ₂, n₂, hn₂, κ, hκ, H15'⟩ := H15 δ hδ.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, err n ≤ δ / 2 := by
    have hev := (herrT.eventually (Iic_mem_nhds (by linarith [hδ.1] : (0 : ℝ) < δ / 2)))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn => hN n hn⟩
  refine ⟨min ξ₁ (min ξ₂ ξ₃), lt_min hξ₁ (lt_min hξ₂ hξ₃),
    max n₂ (max n₃ (max N (max r 1))), by positivity, ?_⟩
  intro lam hlam
  have hlampos : 0 < lam := by linarith
  have hκpos := hκ.1
  refine ⟨Real.sqrt κ / (2 * lam), by positivity, ?_⟩
  intro γ hγ C n hn p hreg D hD L
  -- basic facts
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hnr : r ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hnN : N ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn3 : n₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_left _ _) hn
  have hreg1 : Regime n r p d₁ ξ₁ :=
    regime_mono hn1 hreg (le_max_left _ _) (min_le_left _ _)
  have hreg2 : Regime n r p d₂ ξ₂ :=
    regime_mono hn1 hreg (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hreg3 : Regime n r p d₃ ξ₃ :=
    regime_mono hn1 hreg (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp := regime_p hn1 hd₁ hreg1
  have H47n := H47 d₃ ξ₃ le_rfl hξ₃ le_rfl n hn3 p hreg3
  -- lower bounds on L
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpr0 : 0 < Real.rpow (p : ℝ) (1 / ((r : ℝ) - 1)) := Real.rpow_pos_of_pos hp.1 _
  have hpr1 : Real.rpow (p : ℝ) (1 / ((r : ℝ) - 1)) ≤ 1 := by
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    exact Real.rpow_le_one hp.1.le hp.2.le (div_nonneg (by norm_num) (by linarith))
  have h4er : 4 * Real.exp 1 * (r : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) / Real.rpow (p : ℝ) (1 / ((r : ℝ) - 1)) :=
    le_div_self (by positivity) hpr0 hpr1
  have hLbig : 4 * Real.exp 1 * (r : ℝ) ≤ L := le_trans h4er (le_trans H47n (min_le_left _ _))
  have hLgap : 4 * Real.exp 1 * (r : ℝ) ≤ gap0 / 2 * L := le_trans h4er (le_trans H47n (min_le_right _ _))
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hL1, hLr, hgapL⟩ := L_facts (r : ℝ) L gap0 (Real.exp 1) he1 hr2 hLbig hLgap
  have hLpos : 0 < L := by linarith
  refine ⟨?_, ?_⟩
  · -- impossibility
    intro hDc Ω _ μ _ f hfm hdeg hnorm
    have H := H15' n hn2 p hreg2
    obtain ⟨hpL, Hf⟩ := H
    have hpLpos : 0 < (p : ℝ) * L ^ r := by linarith
    have hsk : Real.sqrt κ ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 1 / Real.exp 1 ≤ 1 := by rw [div_le_one (Real.exp_pos 1)]; exact he1
      linarith [hκ.2]
    set τr : ℝ := Real.sqrt κ / ((p : ℝ) * L ^ r) with hτr
    have hτr0 : 0 ≤ τr := by positivity
    have hτr1 : τr ≤ 1 := by
      rw [hτr, div_le_one hpLpos]; linarith
    let τ₀ : unitInterval := ⟨τr, hτr0, hτr1⟩
    have hNS : noiseSensitivity p τ₀ μ f ≤ ENNReal.ofReal (κ * scale n r p) := by
      have hA2 := claim_A_2 n r hr p τ₀ hp μ f hfm
      have hA1 := claim_A_1 n r hr p hp μ f hfm D hD.le hdeg
      calc noiseSensitivity p τ₀ μ f
          ≤ ENNReal.ofReal (2 * (τ₀ : ℝ)) * influence p μ f := hA2
        _ ≤ ENNReal.ofReal (2 * (τ₀ : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal (lam * L)) := by
            gcongr
            exact le_trans hA1 (by gcongr)
        _ = ENNReal.ofReal (2 * τr * (D * (lam * L))) := by
            rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * τr),
              ENNReal.ofReal_mul (p := D) hD.le]
        _ ≤ ENNReal.ofReal (κ * scale n r p) := by
            apply ENNReal.ofReal_le_ofReal
            have hDc' : D * (lam * L) ≤ Real.sqrt κ / (2 * lam) * (p : ℝ) * L ^ r * (lam * L) :=
              mul_le_mul_of_nonneg_right hDc (by positivity)
            have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκpos.le
            calc 2 * τr * (D * (lam * L))
                ≤ 2 * τr * (Real.sqrt κ / (2 * lam) * (p : ℝ) * L ^ r * (lam * L)) := by
                  gcongr
              _ = κ * L := by
                  have hp0 : (p : ℝ) ≠ 0 := hp.1.ne'
                  have hL0 : L ≠ 0 := hLpos.ne'
                  have hlam0 : lam ≠ 0 := hlampos.ne'
                  rw [hτr]; field_simp; rw [Real.sq_sqrt hκpos.le]
              _ = κ * scale n r p := rfl
    have hsucc := Hf Ω μ f hfm ⟨τ₀, le_refl _, hNS⟩
    refine le_trans (measureReal_mono ?_) hsucc
    intro z hz
    exact success_mono_gamma hγ.2 hz
  · -- achievability
    intro hCD
    have hk1 : (1 + ε) * L ≤ (⌈(1 + ε) * L⌉₊ : ℕ) := Nat.le_ceil _
    have hk2 : ((⌈(1 + ε) * L⌉₊ : ℕ) : ℝ) < (1 + ε) * L + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith [hε.1]) hLpos.le)
    set k : ℕ := ⌈(1 + ε) * L⌉₊ with hk
    obtain ⟨hk3L, hrk', hkα⟩ := k_facts ε L gap0 η (rootFactor r) (k : ℝ) (r : ℝ) hL1 hLr hgapL
      hgapη hk1 hk2 (by linarith [hε.2]) hε.1
    have hrk : r ≤ k := by exact_mod_cast hrk'
    -- probability of the good event from Lemma 2.2
    have H22n := H22 n hnr p hreg1
    have herr := hN n hnN
    set Bad : Set (Cube n r) := {G | (independenceNumber G : ℝ) ∉ Set.Icc
        ((1 - η) * rootFactor r * scale n r p) ((1 + η) * rootFactor r * scale n r p)} with hBad
    have hBad_le : (graphLaw n r p).real Bad ≤ δ / 2 := le_trans H22n herr
    have hgood : 1 - δ / 2 ≤ (graphLaw n r p).real {G | k ≤ independenceNumber G} := by
      have hsub : Badᶜ ⊆ {G | k ≤ independenceNumber G} := by
        intro G hG
        simp only [hBad, Set.mem_compl_iff, Set.mem_setOf_eq, not_not, Set.mem_Icc] at hG
        show k ≤ independenceNumber G
        have : (k : ℝ) ≤ independenceNumber G := le_trans hkα hG.1
        exact_mod_cast this
      have hc : (graphLaw n r p).real Badᶜ = 1 - (graphLaw n r p).real Bad := by
        rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
      have := measureReal_mono (μ := graphLaw n r p) hsub
      linarith
    have hkn : k ≤ n := by
      by_contra hcon
      push Not at hcon
      have hempty : {G : Cube n r | k ≤ independenceNumber G} = ∅ := by
        ext G
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (indep_le G) hcon
      rw [hempty] at hgood
      simp at hgood
      linarith [hδ.2]
    obtain ⟨hInf, -, hproj⟩ := theorem_2_1 n r k hr hrk hkn p hp
    set D' : ℕ := ⌊C * (p : ℝ) * L ^ r⌋₊ with hD'
    have hCpos : 0 < C := by
      show 0 < 56 / (γ * δ)
      have := hγ.1; have := hδ.1; positivity
    have hpLr : 0 < (p : ℝ) * L ^ r := by have := hp.1; positivity
    have hCpL : 0 ≤ C * (p : ℝ) * L ^ r := by
      have := hp.1; positivity
    obtain ⟨hdeg, hnorm, hprob⟩ := hproj D' γ hγ.1
    refine ⟨fourierProjection p D' (selector (n := n) (r := r) k), ?_, hCD, ?_, hk3L, ?_, ?_⟩
    · exact degreeLE_mono hdeg (Nat.floor_le hCpL)
    · refine le_trans hnorm ?_
      rw [ENNReal.ofReal_natCast]
    · exact mul_le_mul_of_nonneg_right hlam hLpos.le
    · -- success probability
      have hsub : {G : Cube n r | ExactSize k γ G (fourierProjection p D' (selector (n := n) (r := r) k) G)} ⊆
          {G : Cube n r | Success ε γ p G (fourierProjection p D' (selector (n := n) (r := r) k) G)} := by
        intro G hG
        obtain ⟨I, hI, hcard, hcl⟩ := hG
        refine ⟨I, hI, ?_, hcl⟩
        rw [hcard]; exact hk1
      have hmono := measureReal_mono (μ := graphLaw n r p) hsub
      have hIreal : (detInfluence p (selector (n := n) (r := r) k)).toReal ≤
          2 * (p : ℝ) * k * Nat.choose k r :=
        ENNReal.toReal_le_of_le_ofReal (by have := hp.1; positivity) hInf
      have hkpos : (0 : ℝ) < k := by
        have : (r : ℝ) ≤ k := by exact_mod_cast hrk
        linarith
      have hchoose := choose_le k r L hLpos.le hk3L
      have hD'1 : C * (p : ℝ) * L ^ r < (D' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hratio : (detInfluence p (selector (n := n) (r := r) k)).toReal / (γ * k * ((D' : ℝ) + 1))
          ≤ δ / 2 := by
        have hden : 0 < γ * k * ((D' : ℝ) + 1) := by
          have := hγ.1; positivity
        rw [div_le_iff₀ hden]
        have hγδ : C * (γ * δ) = 56 := by
          show 56 / (γ * δ) * (γ * δ) = 56
          have := hγ.1; have := hδ.1
          field_simp
        have h1 : 2 * (p : ℝ) * k * Nat.choose k r ≤ 28 * (p : ℝ) * k * L ^ r := by
          have := hp.1
          calc 2 * (p : ℝ) * k * Nat.choose k r ≤ 2 * (p : ℝ) * k * (14 * L ^ r) :=
                mul_le_mul_of_nonneg_left hchoose (by positivity)
            _ = 28 * (p : ℝ) * k * L ^ r := by ring
        have h2 : 28 * (p : ℝ) * k * L ^ r ≤ δ / 2 * (γ * k * ((D' : ℝ) + 1)) := by
          have hγ0 := hγ.1
          have hδ0 := hδ.1
          have e1 : δ / 2 * (γ * k * (C * (p : ℝ) * L ^ r)) = 28 * (p : ℝ) * k * L ^ r := by
            have : δ / 2 * (γ * k * (C * (p : ℝ) * L ^ r)) =
                (C * (γ * δ)) / 2 * ((p : ℝ) * k * L ^ r) := by ring
            rw [this, hγδ]; ring
          rw [← e1]
          gcongr
        linarith
      unfold detSuccessProbability
      linarith
