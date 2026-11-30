-- Prove2me | solution 1 for RecGaussColoring.Main.DN.rounds_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:30:48.763573+00:00
-- url     : https://prove2.me/submissions/1017e64c-6970-4334-a0fd-fe4c9c98ccf3

import Theorems.hex_47.hex_e7.Thm_RecGaussColoring_Main_DN_round_step

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN6R

open RecGaussColoring.Main RecGaussColoring.Main.DN

/-- The hypothesis shape of `round_step` for a fixed `ζ`, `P`, `I`, `r0`. -/
def StepSpec (I : Graph3) (P : Prm) (r0 : Fin I.n) (ζ : ℝ) : Prop :=
  ∀ (S T : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ), RoundCore I r0 S T δ Δ →
    (I.n : ℝ) ^ ζ * (P.psi I.n : ℝ) ≤ Δ → (I.n : ℝ) ^ ζ * Δ ≤ (δ : ℝ) * (P.psi I.n : ℝ) →
    (∃ out, roundStep I P r0 S T δ = RStep.prog out) ∨
    ∃ (S' T' : Finset (Fin I.n)) (δ' : ℚ), roundStep I P r0 S T δ = RStep.next S' T' δ' ∧
      RoundCore I r0 S' T' δ' (Δ * (I.n : ℝ) ^ (-ζ)) ∧
      (T'.card : ℝ) ≤ 10 * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
      Δ * (δ : ℝ) * (I.n : ℝ) ^ (-ζ) ≤ (δ' : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
      Δ ^ 2 ≤ 100 * (P.psi I.n : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card)

lemma card_pos_real {α : Type} {s : Finset α} (h : s.Nonempty) : (1 : ℝ) ≤ (s.card : ℝ) := by
  exact_mod_cast Finset.card_pos.2 h

lemma log_sqrt_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.sqrt (x * y)) = (Real.log x + Real.log y) / 2 := by
  rw [Real.log_sqrt (by positivity), Real.log_mul hx.ne' hy.ne']

/-- One round of `round_step`, in logarithmic form. -/
theorem one (I : Graph3) (P : Prm) (r0 : Fin I.n) (ζ G ε K : ℝ)
    (hstep : StepSpec I P r0 ζ)
    (hn : 1 < (I.n : ℝ)) (hpsi : 1 ≤ (P.psi I.n : ℝ))
    (hG : 0 < G) (hε : ε = G / 4) (hζG : ζ ≤ G) (hζ0 : 0 < ζ) (hKζ : ζ ≤ K)
    (h100 : Real.log 100 ≤ ε * Real.log I.n)
    (S T : Finset (Fin I.n)) (δ : ℚ) (D a : ℝ) (hD : 0 < D) (hcore : RoundCore I r0 S T δ D)
    (ha0 : 0 ≤ a)
    (hx : Real.log T.card - Real.log (P.psi I.n) ≤ a * Real.log I.n)
    (he : (K + a) * Real.log I.n ≤ Real.log δ + Real.log (P.psi I.n) - Real.log D)
    (hd : G * Real.log I.n ≤ Real.log D - Real.log (P.psi I.n)) :
    (∃ out, roundStep I P r0 S T δ = RStep.prog out) ∨
    ∃ (S' T' : Finset (Fin I.n)) (δ' : ℚ), roundStep I P r0 S T δ = RStep.next S' T' δ' ∧
      RoundCore I r0 S' T' δ' (D * (I.n : ℝ) ^ (-ζ)) ∧
      Real.log T'.card - Real.log (P.psi I.n) ≤ (a / 2 + ε) * Real.log I.n ∧
      (K + (a / 2 + ε)) * Real.log I.n ≤
        Real.log δ' + Real.log (P.psi I.n) - Real.log (D * (I.n : ℝ) ^ (-ζ)) ∧
      Real.log (D * (I.n : ℝ) ^ (-ζ)) = Real.log D - ζ * Real.log I.n ∧
      (4 * G - 2 * ε) * Real.log I.n ≤ a * Real.log I.n := by
  have hL : 0 < Real.log I.n := Real.log_pos hn
  have hn0 : (0 : ℝ) < I.n := by linarith
  have hψ0 : (0 : ℝ) < P.psi I.n := by linarith
  have hl10 : Real.log 10 ≤ Real.log 100 := Real.log_le_log (by norm_num) (by norm_num)
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hcore.2.2.2.1
  have hT1 := card_pos_real hcore.2.2.1
  have hT0 : (0 : ℝ) < T.card := by linarith
  have hζL : ζ * Real.log I.n ≤ G * Real.log I.n := mul_le_mul_of_nonneg_right hζG hL.le
  have hζK : ζ * Real.log I.n ≤ K * Real.log I.n := mul_le_mul_of_nonneg_right hKζ hL.le
  have haL : 0 ≤ a * Real.log I.n := mul_nonneg ha0 hL.le
  have h4 : (I.n : ℝ) ^ ζ * (P.psi I.n : ℝ) ≤ D := by
    rw [← Real.log_le_log_iff (by positivity) hD, Real.log_mul (by positivity) hψ0.ne',
      Real.log_rpow hn0]
    linarith
  have h5 : (I.n : ℝ) ^ ζ * D ≤ (δ : ℝ) * (P.psi I.n : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) hD.ne',
      Real.log_mul hδ0.ne' hψ0.ne', Real.log_rpow hn0]
    have : (K + a) * Real.log I.n = K * Real.log I.n + a * Real.log I.n := by ring
    linarith
  rcases hstep S T δ D hcore h4 h5 with h | ⟨S', T', δ', hnext, hcore', hT', hδ', hD2⟩
  · exact Or.inl h
  right
  have hT'1 := card_pos_real hcore'.2.2.1
  have hδ'0 : (0 : ℝ) < δ' := by exact_mod_cast hcore'.2.2.2.1
  have hsq : 0 < Real.sqrt ((P.psi I.n : ℝ) * T.card) := Real.sqrt_pos.2 (by positivity)
  have lT' : Real.log T'.card ≤ Real.log 10 + (Real.log (P.psi I.n) + Real.log T.card) / 2 := by
    have := Real.log_le_log (by linarith) hT'
    rwa [Real.log_mul (by norm_num) hsq.ne', log_sqrt_mul hψ0 hT0] at this
  have lδ' : Real.log D + Real.log δ + (-ζ) * Real.log I.n ≤
      Real.log δ' + (Real.log (P.psi I.n) + Real.log T.card) / 2 := by
    have := Real.log_le_log (by positivity) hδ'
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul hD.ne' hδ0.ne',
      Real.log_rpow hn0, Real.log_mul hδ'0.ne' hsq.ne', log_sqrt_mul hψ0 hT0] at this
  have lD2 : Real.log (D ^ 2) ≤ Real.log 100 + Real.log (P.psi I.n) +
      (Real.log (P.psi I.n) + Real.log T.card) / 2 := by
    have := Real.log_le_log (by positivity) hD2
    rwa [Real.log_mul (by positivity) hsq.ne', Real.log_mul (by norm_num) hψ0.ne',
      log_sqrt_mul hψ0 hT0] at this
  rw [Real.log_pow] at lD2
  have hlogD' : Real.log (D * (I.n : ℝ) ^ (-ζ)) = Real.log D - ζ * Real.log I.n := by
    rw [Real.log_mul hD.ne' (by positivity), Real.log_rpow hn0]; ring
  have hGe : 0 ≤ (G - ε) * Real.log I.n := mul_nonneg (by rw [hε]; linarith) hL.le
  refine ⟨S', T', δ', hnext, hcore', ?_, ?_, hlogD', ?_⟩
  · have : (a / 2 + ε) * Real.log I.n = a * Real.log I.n / 2 + ε * Real.log I.n := by ring
    linarith
  · rw [hlogD']
    have e1 : (K + (a / 2 + ε)) * Real.log I.n =
        (K + a) * Real.log I.n - a * Real.log I.n / 2 + ε * Real.log I.n := by ring
    have e2 : (G - ε) * Real.log I.n = G * Real.log I.n - ε * Real.log I.n := by ring
    push_cast at lD2
    linarith
  · have e1 : (4 * G - 2 * ε) * Real.log I.n = 4 * (G * Real.log I.n) - 2 * (ε * Real.log I.n) := by
      ring
    push_cast at lD2
    linarith

/-- Iteration of `round_step` with a logarithmic potential. -/
theorem iter (I : Graph3) (P : Prm) (r0 : Fin I.n) (ζ G ε K : ℝ)
    (hstep : StepSpec I P r0 ζ)
    (hn : 1 < (I.n : ℝ)) (hpsi : 1 ≤ (P.psi I.n : ℝ))
    (hG : 0 < G) (hε : ε = G / 4) (hζG : ζ ≤ G) (hζ0 : 0 < ζ) (hKζ : ζ ≤ K)
    (h100 : Real.log 100 ≤ ε * Real.log I.n) :
    ∀ k : ℕ, ∀ (S T : Finset (Fin I.n)) (δ : ℚ) (D a : ℝ), 0 < D → RoundCore I r0 S T δ D →
      0 ≤ a → a ≤ 2 ^ k * G + 2 * ε →
      Real.log T.card - Real.log (P.psi I.n) ≤ a * Real.log I.n →
      (K + a) * Real.log I.n ≤ Real.log δ + Real.log (P.psi I.n) - Real.log D →
      (G + k * ζ) * Real.log I.n ≤ Real.log D - Real.log (P.psi I.n) →
      rounds I P r0 (k + 1) S T δ ≠ none := by
  have hL : 0 < Real.log I.n := Real.log_pos hn
  have hn0 : (0 : ℝ) < I.n := by linarith
  intro k
  induction k with
  | zero =>
    intro S T δ D a hD hcore ha0 hak hx he hd
    have hd' : G * Real.log I.n ≤ Real.log D - Real.log (P.psi I.n) := by simpa using hd
    rcases one I P r0 ζ G ε K hstep hn hpsi hG hε hζG hζ0 hKζ h100 S T δ D a hD hcore ha0 hx he hd'
      with ⟨out, hout⟩ | ⟨S', T', δ', hnext, -, -, -, -, hbad⟩
    · simp [rounds, hout]
    · exfalso
      have hak' : a * Real.log I.n ≤ (G + 2 * ε) * Real.log I.n :=
        mul_le_mul_of_nonneg_right (by simpa using hak) hL.le
      have hGL : 0 < G * Real.log I.n := mul_pos hG hL
      rw [hε] at hbad hak'
      nlinarith
  | succ k ih =>
    intro S T δ D a hD hcore ha0 hak hx he hd
    have hkL : 0 ≤ ((k + 1 : ℕ) : ℝ) * ζ * Real.log I.n := by positivity
    have hd' : G * Real.log I.n ≤ Real.log D - Real.log (P.psi I.n) := by
      have : (G + ((k + 1 : ℕ) : ℝ) * ζ) * Real.log I.n =
          G * Real.log I.n + ((k + 1 : ℕ) : ℝ) * ζ * Real.log I.n := by ring
      linarith
    rcases one I P r0 ζ G ε K hstep hn hpsi hG hε hζG hζ0 hKζ h100 S T δ D a hD hcore ha0 hx he hd'
      with ⟨out, hout⟩ | ⟨S', T', δ', hnext, hcore', hx', he', hlog, -⟩
    · simp [rounds, hout]
    · have hrec := ih S' T' δ' (D * (I.n : ℝ) ^ (-ζ)) (a / 2 + ε) (by positivity) hcore'
        (by rw [hε]; linarith [hG]) (by rw [pow_succ] at hak; linarith) hx' he' (by
          rw [hlog]
          have : (G + ((k + 1 : ℕ) : ℝ) * ζ) * Real.log I.n =
              (G + (k : ℝ) * ζ) * Real.log I.n + ζ * Real.log I.n := by push_cast; ring
          linarith)
      rw [rounds, hnext]
      exact hrec

end RecGaussColoring.Main.DN6R

open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DN6R in
theorem solution (β θ' : ℝ) (l : ℕ) (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (hθ : (1 - β) / 2 < θ') (hθ1 : θ' < 1 / 4) (hl : 4 / ((l : ℝ) + 1) < 2 * β - 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ R n₀ : ℕ, ∀ (P : Prm) (I : Graph3), n₀ ≤ I.n → GlobalOK P I →
      (I.n : ℝ) ^ θ' ≤ (P.kk I.n : ℝ) → (P.kk I.n : ℝ) ≤ (I.n : ℝ) ^ (θ' + η) →
      (I.n : ℝ) ^ (1 - 2 * θ' - 2 * η) ≤ (P.psi I.n : ℝ) → (P.psi I.n : ℝ) ≤ (I.n : ℝ) ^ (1 - 2 * θ') →
      ∀ Δ : ℝ, (I.n : ℝ) ^ β ≤ Δ → Δ ≤ (I.n : ℝ) →
      ∀ (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ),
        RoundCore I r0 S T δ (Δ * (I.n : ℝ) ^ (-ζ)) →
        Δ ^ 2 * (P.kk I.n : ℝ) * (I.n : ℝ) ^ (-ζ) / (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1)) ≤ (δ : ℝ) →
        (T.card : ℝ) ≤ (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1) + ζ) / (P.kk I.n : ℝ) →
        rounds I P r0 R S T δ ≠ none := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 / ((l : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hlam]
  have hl0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have h4lam : 4 * lam < 2 * β - 1 := by
    have : 4 / ((l : ℝ) + 1) = 4 * lam := by rw [hlam]; ring
    linarith
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (β - 1 + 2 * θ') / 2 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = β - 2 * θ' - 2 * lam := ⟨_, rfl⟩
  have hG : 0 < G := by rw [hGdef]; linarith
  have hM : 0 < M := by rw [hMdef]; linarith
  have hM1 : M < 1 := by rw [hMdef]; linarith
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (1 / G) (one_lt_two : (1 : ℝ) < 2)
  have hk0' : 1 ≤ 2 ^ k0 * G := by
    rw [div_lt_iff₀ hG] at hk0; linarith
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = min (M / 8) (G / ((k0 : ℝ) + 1)) := ⟨_, rfl⟩
  have hk1 : (0 : ℝ) < (k0 : ℝ) + 1 := by positivity
  have hζ0 : 0 < ζ := by rw [hζdef]; exact lt_min (by positivity) (by positivity)
  have hζM : ζ ≤ M / 8 := by rw [hζdef]; exact min_le_left _ _
  have hζk : ζ * ((k0 : ℝ) + 1) ≤ G := by
    have : ζ ≤ G / ((k0 : ℝ) + 1) := by rw [hζdef]; exact min_le_right _ _
    rwa [le_div_iff₀ hk1] at this
  have hζG : ζ ≤ G := by nlinarith [(Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0)]
  obtain ⟨n₁, hn₁⟩ := round_step ζ hζ0
  -- logarithmic threshold
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log 100 ≤ G / 4 * Real.log n := by
    have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (Real.log 100 / (G / 4)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    simp only [Function.comp] at this
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  refine ⟨ζ, hζ0, M / 16, by positivity, k0 + 1, max (max n₁ N) 2, ?_⟩
  intro P I hn hOK hkk1 hkk2 hψ1 hψ2 Δ hΔ1 hΔ2 r0 S T δ hcore hδ hT
  have hn2 : 2 ≤ I.n := le_of_max_le_right hn
  have hnr : (1 : ℝ) < I.n := by exact_mod_cast (by omega : 1 < I.n)
  have hn0 : (0 : ℝ) < I.n := by linarith
  have hL : 0 < Real.log I.n := Real.log_pos hnr
  have hpsi : (1 : ℝ) ≤ P.psi I.n := by exact_mod_cast hOK.1
  have hψ0 : (0 : ℝ) < P.psi I.n := by linarith
  have hkk0 : (0 : ℝ) < P.kk I.n := lt_of_lt_of_le (by positivity) hkk1
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ1
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hcore.2.2.2.1
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hcore.2.2.1
  -- logarithmic forms of the hypotheses
  have lkk : θ' * Real.log I.n ≤ Real.log (P.kk I.n) := by
    rw [← Real.log_rpow hn0]; exact Real.log_le_log (by positivity) hkk1
  have lψ1 : (1 - 2 * θ' - 2 * (M / 16)) * Real.log I.n ≤ Real.log (P.psi I.n) := by
    rw [← Real.log_rpow hn0]; exact Real.log_le_log (by positivity) hψ1
  have lψ2 : Real.log (P.psi I.n) ≤ (1 - 2 * θ') * Real.log I.n := by
    rw [← Real.log_rpow hn0]; exact Real.log_le_log hψ0 hψ2
  have lΔ : β * Real.log I.n ≤ Real.log Δ := by
    rw [← Real.log_rpow hn0]; exact Real.log_le_log (by positivity) hΔ1
  have lδ : 2 * Real.log Δ + Real.log (P.kk I.n) + (-ζ) * Real.log I.n -
      (1 + lam) * Real.log I.n ≤ Real.log δ := by
    have h := Real.log_le_log (by positivity) hδ
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hn0,
      Real.log_rpow hn0] at h
    push_cast at h
    have e : (1 + lam) * Real.log I.n = Real.log I.n + lam * Real.log I.n := by ring
    linarith
  have lT : Real.log T.card ≤ (1 + lam + ζ) * Real.log I.n - Real.log (P.kk I.n) := by
    have := Real.log_le_log hT0 hT
    rwa [Real.log_div (by positivity) (by positivity), Real.log_rpow hn0] at this
  have lD : Real.log (Δ * (I.n : ℝ) ^ (-ζ)) = Real.log Δ - ζ * Real.log I.n := by
    rw [Real.log_mul hΔ0.ne' (by positivity), Real.log_rpow hn0]; ring
  have hstep : StepSpec I P r0 ζ := fun S T δ Δ h1 h2 h3 =>
    hn₁ P I (le_trans (le_max_left _ _) (le_of_max_le_left hn)) hOK r0 S T δ Δ h1 h2 h3
  have h100 := hN I.n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  -- apply the iteration
  have hlam4 : lam < 1 / 4 := by linarith
  have hθ0 : 0 < θ' := by linarith
  refine iter I P r0 ζ G (G / 4) (β - 2 * θ' - 2 * lam - 4 * (M / 16) - ζ) hstep hnr hpsi hG rfl hζG
    hζ0 (by rw [hMdef] at hζM ⊢; linarith) h100 k0 S T δ (Δ * (I.n : ℝ) ^ (-ζ))
    (lam + ζ + θ' + 2 * (M / 16)) (by positivity) hcore (by positivity) (by nlinarith) ?_ ?_ ?_
  · have e : (lam + ζ + θ' + 2 * (M / 16)) * Real.log I.n =
        lam * Real.log I.n + ζ * Real.log I.n + θ' * Real.log I.n + 2 * (M / 16) * Real.log I.n := by
      ring
    have e2 : (1 + lam + ζ) * Real.log I.n = Real.log I.n + lam * Real.log I.n + ζ * Real.log I.n := by
      ring
    have e3 : (1 - 2 * θ' - 2 * (M / 16)) * Real.log I.n =
        Real.log I.n - 2 * (θ' * Real.log I.n) - 2 * (M / 16) * Real.log I.n := by ring
    linarith
  · rw [lD]
    have e : (β - 2 * θ' - 2 * lam - 4 * (M / 16) - ζ + (lam + ζ + θ' + 2 * (M / 16))) * Real.log I.n
        = β * Real.log I.n - θ' * Real.log I.n - lam * Real.log I.n - 2 * (M / 16) * Real.log I.n := by
      ring
    have e2 : (1 + lam) * Real.log I.n = Real.log I.n + lam * Real.log I.n := by ring
    have e3 : (1 - 2 * θ' - 2 * (M / 16)) * Real.log I.n =
        Real.log I.n - 2 * (θ' * Real.log I.n) - 2 * (M / 16) * Real.log I.n := by ring
    linarith
  · rw [lD]
    have hc : G + (k0 : ℝ) * ζ ≤ β - ζ - 1 + 2 * θ' := by
      have : ζ * ((k0 : ℝ) + 1) = (k0 : ℝ) * ζ + ζ := by ring
      linarith
    have := mul_le_mul_of_nonneg_right hc hL.le
    have e : (β - ζ - 1 + 2 * θ') * Real.log I.n =
        β * Real.log I.n - ζ * Real.log I.n - Real.log I.n + 2 * (θ' * Real.log I.n) := by ring
    have e3 : (1 - 2 * θ') * Real.log I.n = Real.log I.n - 2 * (θ' * Real.log I.n) := by ring
    linarith
