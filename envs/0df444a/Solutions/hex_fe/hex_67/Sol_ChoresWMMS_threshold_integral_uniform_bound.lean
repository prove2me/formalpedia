-- Prove2me | solution 1 for ChoresWMMS.threshold_integral_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:39:46.362634+00:00
-- url     : https://prove2.me/submissions/54bd47dc-89ce-43da-8272-ff0ced2a7a23

import Theorems.hex_cf.hex_4f.Thm_ChoresWMMS_threshold_function_regularity

open Finset MeasureTheory Set

theorem solution {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ q ∈ Icc a b, ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) ≤
        ENNReal.ofReal C := by
  obtain ⟨i0, hi0⟩ := hws'
  have hwpos : 0 < wstar := hi0 ▸ hw i0
  -- profiles at scale q, in the form of `threshold_function_regularity`
  let Nq : ℝ → ℝ → ℝ := fun q t =>
    q * t * ω t * ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ)
  have reg := fun q (hq : 0 < q) => ChoresWMMS.threshold_function_regularity w lam hw hlam p hp
    q hq wstar hws ⟨i0, hi0⟩ ω hω (fun t => ∑ h, max (p h - q * t * ω t) 0) (Nq q)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨-, ⟨T, hT⟩, -⟩ := reg a ha
  set T' := max T 1 with hT'
  have hT'pos : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K : ℝ := b * (Fintype.card M) * wstar with hK
  refine ⟨K * T', fun q hq => ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le ha hq.1
  obtain ⟨hbq, -, -⟩ := reg q hq0
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) ≤
      (Ioc 0 T').indicator (fun _ => ENNReal.ofReal K) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have heq : q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t =
        Nq q t / t := by simp only [Nq, mul_assoc]
    rw [heq]
    by_cases htT : t ≤ T'
    · rw [indicator_of_mem (show t ∈ Ioc 0 T' from ⟨ht0, htT⟩)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ ht0]
      have h1 := (hbq t ht0).2
      have h2 : q * (Fintype.card M) * wstar * t ≤ K * t := by
        rw [hK]
        have : 0 ≤ (Fintype.card M : ℝ) * wstar * t := by positivity
        nlinarith [hq.2]
      linarith
    · push Not at htT
      have hTt : T ≤ t := le_trans (le_max_left _ _) htT.le
      obtain ⟨hωt, hNa, -⟩ := hT t hTt
      have hpos : 0 < a * t * ω t := by rw [hωt]; positivity
      have hcard : (univ.filter (fun h => a * t * ω t < p h)).card = 0 := by
        have : a * t * ω t * ((univ.filter (fun h => a * t * ω t < p h)).card : ℝ) = 0 := hNa
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hpos.ne'
        · exact_mod_cast h
      have hsub : univ.filter (fun h => q * t * ω t < p h) ⊆
          univ.filter (fun h => a * t * ω t < p h) := by
        intro h hh
        have hle : a * t * ω t ≤ q * t * ω t := by
          have : 0 ≤ t * ω t := by rw [hωt]; positivity
          nlinarith [hq.1]
        rw [mem_filter] at hh ⊢
        exact ⟨mem_univ _, lt_of_le_of_lt hle hh.2⟩
      have hq0' : (univ.filter (fun h => q * t * ω t < p h)).card = 0 :=
        Nat.eq_zero_of_le_zero (hcard ▸ card_le_card hsub)
      simp [Nq, hq0']
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal
        (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t)
      ≤ ∫⁻ t in Ioi 0, (Ioc 0 T').indicator (fun _ => ENNReal.ofReal K) t :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal K * (volume.restrict (Ioi 0)) (Ioc 0 T') :=
        lintegral_indicator_const measurableSet_Ioc _
    _ ≤ ENNReal.ofReal K * volume (Ioc (0 : ℝ) T') := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (K * T') := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul' hT'pos.le]
