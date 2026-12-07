-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:33:03.097102+00:00
-- url     : https://prove2.me/submissions/5e4213ad-53f1-4202-9170-44cfd0f27b76

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_e9.hex_42.Def_ComplementarySourcing_Supplement_NoRiskM_game
import Definitions.hex_43.hex_71.Def_ComplementarySourcing_Supplement_NoRiskS_game

open ComplementarySourcing
open ComplementarySourcing.Supplement

open Filter

/-- **Theorem 1** (First Mover Disadvantage: No Market Risk). Comparing Model (M) with Model (S)
without market risk:
1. if `αrµ ≤ 0.46`, then `π^{M∗}_m − π^{S∗}_m = π^{S∗}_s − π^{M∗}_s > 0`;
2. if `1 ≤ αrµ ≤ 1.08`, then `π^{M∗}_m − π^{S∗}_m = π^{S∗}_s − π^{M∗}_s < 0`;
3. if `αrµ ≥ √2`, the first-mover disadvantage is zero: every profit is `+∞` in both models.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), Theorem 1, p.11 (PDF 11); proof pp.A9–A11 (PDF 37–39).

**Formalization Note.** Parts 1–2 hold for every equilibrium `(sM, xM, wM)` of Model (M) and
every equilibrium `(sS, xS, wS)` of Model (S); `π^{M∗}_s` is the follower's payoff at the
equilibrium leader move. Part 3 is the regime of Proposition 1(1), where efforts are `+∞` and no
finite equilibrium exists, so the printed `π^M_m − π^S_m = 0` is a difference of infinite values.
It is read as: for all follower strategies `sM`, `sS`, each leader's optimal value (an `EReal`
supremum over feasible moves) is `⊤`, and along every sequence of feasible leader moves whose
leader profit tends to `+∞` the follower's profit also tends to `+∞`. `0 < r` is the reading of
"unit profit": at `r = 0` every profit is `0` and part 1's strict inequality fails. -/
theorem solution {μ α r : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hr : 0 < r) :
    (∀ (sM sS : ℝ × ℝ → Unit → ℝ) (xM wM xS wS : ℝ),
        (Supplement.NoRiskM.game μ α r).IsEquilibrium sM (xM, wM) →
        (Supplement.NoRiskS.game μ α r).IsEquilibrium sS (xS, wS) →
        α * r * μ ≤ 0.46 →
          (Supplement.NoRiskM.game μ α r).leaderPayoff (xM, wM) (sM (xM, wM)) -
                (Supplement.NoRiskS.game μ α r).followerPayoff (xS, wS) () (sS (xS, wS) ()) =
              (Supplement.NoRiskS.game μ α r).leaderPayoff (xS, wS) (sS (xS, wS)) -
                (Supplement.NoRiskM.game μ α r).followerPayoff (xM, wM) () (sM (xM, wM) ()) ∧
            (Supplement.NoRiskM.game μ α r).leaderPayoff (xM, wM) (sM (xM, wM)) -
                (Supplement.NoRiskS.game μ α r).followerPayoff (xS, wS) () (sS (xS, wS) ()) > 0) ∧
    (∀ (sM sS : ℝ × ℝ → Unit → ℝ) (xM wM xS wS : ℝ),
        (Supplement.NoRiskM.game μ α r).IsEquilibrium sM (xM, wM) →
        (Supplement.NoRiskS.game μ α r).IsEquilibrium sS (xS, wS) →
        1 ≤ α * r * μ → α * r * μ ≤ 1.08 →
          (Supplement.NoRiskM.game μ α r).leaderPayoff (xM, wM) (sM (xM, wM)) -
                (Supplement.NoRiskS.game μ α r).followerPayoff (xS, wS) () (sS (xS, wS) ()) =
              (Supplement.NoRiskS.game μ α r).leaderPayoff (xS, wS) (sS (xS, wS)) -
                (Supplement.NoRiskM.game μ α r).followerPayoff (xM, wM) () (sM (xM, wM) ()) ∧
            (Supplement.NoRiskM.game μ α r).leaderPayoff (xM, wM) (sM (xM, wM)) -
                (Supplement.NoRiskS.game μ α r).followerPayoff (xS, wS) () (sS (xS, wS) ()) < 0) ∧
    (Real.sqrt 2 ≤ α * r * μ →
      ∀ sM sS : ℝ × ℝ → Unit → ℝ,
        (Supplement.NoRiskM.game μ α r).IsFollowerStrategy sM →
        (Supplement.NoRiskS.game μ α r).IsFollowerStrategy sS →
          (⨆ a : {a // a ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible},
              (((Supplement.NoRiskM.game μ α r).leaderPayoff a.1 (sM a.1) : ℝ) : EReal)) = ⊤ ∧
          (⨆ a : {a // a ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible},
              (((Supplement.NoRiskS.game μ α r).leaderPayoff a.1 (sS a.1) : ℝ) : EReal)) = ⊤ ∧
          (∀ u : ℕ → ℝ × ℝ, (∀ n, u n ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible) →
            Tendsto (fun n => (Supplement.NoRiskM.game μ α r).leaderPayoff (u n) (sM (u n)))
                atTop atTop →
              Tendsto (fun n =>
                  (Supplement.NoRiskM.game μ α r).followerPayoff (u n) () (sM (u n) ()))
                atTop atTop) ∧
          (∀ u : ℕ → ℝ × ℝ, (∀ n, u n ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible) →
            Tendsto (fun n => (Supplement.NoRiskS.game μ α r).leaderPayoff (u n) (sS (u n)))
                atTop atTop →
              Tendsto (fun n =>
                  (Supplement.NoRiskS.game μ α r).followerPayoff (u n) () (sS (u n) ()))
                atTop atTop)) := by
                  obtain ⟨a, ha⟩ : ∃ a, a = α * r * μ := ⟨_, rfl⟩
                  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (mul_nonneg hα hr.le) hμ.le
                  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ → ℝ, ∀ z t, ℓ z t = (1-t)*z + t*(1-t)*(1+a*z)^2 - z^2/2 :=
                    ⟨_, fun _ _ => rfl⟩
                  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ z t, f z t = t*z + t^2*(1+a*z)^2/2 := ⟨_, fun _ _ => rfl⟩
                  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → ℝ, ∀ V s, P V s =
                      (2*V-1) - 4*a*(1+a*V)*s + (1+8*a+4*a^2*V)*s^2 - 4*a*s^3 := ⟨_, fun _ _ => rfl⟩
                  have hDpos : a^2 < 2 → ∀ t, 0 ≤ t → t ≤ 1 → 0 < 1 - 2*a^2*t*(1-t) := by
                    intro ha2 t _ _
                    nlinarith only [ha2, mul_nonneg (sq_nonneg a) (sq_nonneg (2*t-1))]
                  have hvert : ∀ t zv, zv * (1 - 2*a^2*t*(1-t)) = (1-t)*(1+2*a*t) → ∀ z,
                      ℓ zv t - ℓ z t = (1 - 2*a^2*t*(1-t))/2 * (z - zv)^2 := by
                    intro t zv hzv z
                    rw [hℓ, hℓ]
                    linear_combination (z - zv) * hzv
                  have hPid : ∀ V s zv, zv * (1 - 2*a^2*s*(1-s)) = (1-s)*(1+2*a*s) →
                      P V s = 2 * (1 - 2*a^2*s*(1-s)) * (V - ℓ zv s) := by
                    intro V s zv hzv
                    rw [hP, hℓ]
                    linear_combination ((1-s)*(1+2*a*s) - zv * (1 - 2*a^2*s*(1-s))) * hzv
                  have hvex : a^2 < 2 → ∀ t, 0 ≤ t → t ≤ 1 →
                      ∃ zv, 0 ≤ zv ∧ zv * (1 - 2*a^2*t*(1-t)) = (1-t)*(1+2*a*t) := by
                    intro ha2 t ht0 ht1
                    have hD := hDpos ha2 t ht0 ht1
                    have hB : 0 ≤ (1-t)*(1+2*a*t) :=
                      mul_nonneg (by linarith only [ht1]) (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two ha0) ht0))
                    exact ⟨_, div_nonneg hB hD.le, div_mul_cancel₀ _ hD.ne'⟩
                  have focz : a^2 < 2 → ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) →
                      z * (1 - 2*a^2*t*(1-t)) = (1-t)*(1+2*a*t) := by
                    intro ha2 z t hz ht0 ht1 hmax
                    have hD := hDpos ha2 t ht0 ht1
                    obtain ⟨zv, hzv0, hzv⟩ := hvex ha2 t ht0 ht1
                    have h := hmax zv t hzv0 ht0 ht1
                    have h2 := hvert t zv hzv z
                    have h3 : (z - zv)^2 ≤ 0 := by
                      by_contra hc
                      push Not at hc
                      have := mul_pos (half_pos hD) hc
                      have e : (1 - 2*a^2*t*(1-t))/2 = (1 - 2*a^2*t*(1-t))/2 := rfl
                      linarith only [this, h, h2]
                    have h4 : z = zv := by
                      have := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h3 (sq_nonneg _))
                      linarith only [this]
                    rw [h4]; exact hzv
                  have cubic : ∀ V, (∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ P V s) → 0 < P V 1 → ∀ t1 t2, 0 ≤ t1 → t1 < t2 →
                      t2 ≤ 1 → P V t1 = 0 → P V t2 = 0 → False := by
                    intro V hpos h1 t1 t2 ht1 h12 ht2 hp1 hp2
                    obtain ⟨c, hc⟩ : ∃ c, c = 1+8*a+4*a^2*V - 4*a*(t1+t2) := ⟨_, rfl⟩
                    have fac : ∀ s, P V s = (s-t1)*(s-t2)*(c - 4*a*s) := by
                      intro s
                      have : (t1 - t2) * (P V s - (s-t1)*(s-t2)*(c - 4*a*s)) =
                          (s-t2) * P V t1 - (s-t1) * P V t2 := by
                        rw [hP, hP, hP, hc]; ring
                      rw [hp1, hp2, mul_zero, mul_zero, sub_zero] at this
                      have hne : t1 - t2 ≠ 0 := by linarith only [h12]
                      have := (mul_eq_zero.mp this).resolve_left hne
                      linarith only [this]
                    have e1 := fac 1
                    have em := fac ((t1+t2)/2)
                    have hm := hpos ((t1+t2)/2) (by linarith only [ht1, h12]) (by linarith only [h12, ht2])
                    have hc1 : 0 < c - 4*a := by
                      by_contra hcc
                      push Not at hcc
                      have : (1-t1)*(1-t2)*(c - 4*a*1) ≤ 0 :=
                        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith only [h12, ht2])
                          (by linarith only [ht2])) (by linarith only [hcc])
                      linarith only [this, e1, h1]
                    have hc2 : c - 4*a*((t1+t2)/2) ≤ 0 := by
                      by_contra hcc
                      push Not at hcc
                      have hneg : ((t1+t2)/2-t1)*((t1+t2)/2-t2) < 0 := by
                        have e : ((t1+t2)/2-t1)*((t1+t2)/2-t2) = -((t2-t1)/2)^2 := by ring
                        rw [e]; have := pow_pos (by linarith only [h12] : (0:ℝ) < (t2-t1)/2) 2; linarith only [this]
                      have := mul_neg_of_neg_of_pos hneg hcc
                      linarith only [this, em, hm]
                    have : 0 ≤ a * (1 - (t1+t2)/2) := mul_nonneg ha0 (by linarith only [h12, ht2])
                    linarith only [hc1, hc2, this]
                  have uniq : a^2 < 2 → ∀ z1 t1 z2 t2, 0 ≤ z1 → 0 ≤ t1 → t1 ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z1 t1) →
                      0 ≤ z2 → 0 ≤ t2 → t2 ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z2 t2) → z1 = z2 ∧ t1 = t2 := by
                    intro ha2 z1 t1 z2 t2 hz1 ht10 ht11 hm1 hz2 ht20 ht21 hm2
                    have hV : ℓ z2 t2 = ℓ z1 t1 := le_antisymm (hm1 _ _ hz2 ht20 ht21) (hm2 _ _ hz1 ht10 ht11)
                    have hf1 := focz ha2 z1 t1 hz1 ht10 ht11 hm1
                    have hf2 := focz ha2 z2 t2 hz2 ht20 ht21 hm2
                    have hpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ P (ℓ z1 t1) s := by
                      intro s hs0 hs1
                      have hD := hDpos ha2 s hs0 hs1
                      obtain ⟨zv, hzv0, hzv⟩ := hvex ha2 s hs0 hs1
                      rw [hPid _ s _ hzv]
                      have := hm1 _ s hzv0 hs0 hs1
                      have h' : 0 ≤ ℓ z1 t1 - ℓ zv s := by linarith only [this]
                      exact mul_nonneg (mul_nonneg zero_le_two hD.le) h'
                    have hP1 : P (ℓ z1 t1) t1 = 0 := by rw [hPid _ t1 z1 hf1]; ring
                    have hP2 : P (ℓ z1 t1) t2 = 0 := by rw [hPid _ t2 z2 hf2, hV]; ring
                    have hVh : 1/2 ≤ ℓ z1 t1 := by
                      have := hm1 1 0 zero_le_one le_rfl zero_le_one
                      have e : ℓ 1 0 = 1/2 := by rw [hℓ]; ring
                      linarith only [this, e]
                    have hPone : 0 < P (ℓ z1 t1) 1 := by
                      have : P (ℓ z1 t1) 1 = 2 * ℓ z1 t1 := by rw [hP]; ring
                      rw [this]; linarith only [hVh]
                    have ht : t1 = t2 := by
                      rcases lt_trichotomy t1 t2 with h | h | h
                      · exact (cubic _ hpos hPone t1 t2 ht10 h ht21 hP1 hP2).elim
                      · exact h
                      · exact (cubic _ hpos hPone t2 t1 ht20 h ht11 hP2 hP1).elim
                    subst ht
                    refine ⟨?_, rfl⟩
                    have hD := hDpos ha2 t1 ht10 ht11
                    have : (z1 - z2) * (1 - 2*a^2*t1*(1-t1)) = 0 := by linear_combination hf1 - hf2
                    have := (mul_eq_zero.mp this).resolve_right hD.ne'
                    linarith only [this]
                  have inter : 0 < a → ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) → 0 < t ∧ t < 1 := by
                    intro hapos z t hz ht0 ht1 hmax
                    have hpa : (0:ℝ) < 2*(1+a)^2 := mul_pos two_pos (pow_pos (add_pos_of_pos_of_nonneg one_pos ha0) 2)
                    obtain ⟨τ, hτ0, hτ'⟩ : ∃ τ, 0 < τ ∧ τ * (2*(1+a)^2) = a :=
                      ⟨_, div_pos hapos hpa, div_mul_cancel₀ _ hpa.ne'⟩
                    have hτ : τ * (1+a)^2 = a/2 := by linarith only [hτ']
                    have hτ1 : τ ≤ 1 := by
                      by_contra hc; push Not at hc
                      have h1 : 1 * (1+a)^2 < τ * (1+a)^2 := mul_lt_mul_of_pos_right hc (pow_pos (add_pos_of_pos_of_nonneg one_pos ha0) 2)
                      nlinarith only [h1, hτ, hapos]
                    have h := hmax 1 τ zero_le_one hτ0.le hτ1
                    have hexp : ℓ 1 τ = 1/2 + a/2 - τ * (1 + a/2) := by
                      rw [hℓ]; linear_combination (1 - τ) * hτ
                    have hlt : τ * (1 + a/2) < τ * (1+a)^2 :=
                      mul_lt_mul_of_pos_left (by nlinarith only [hapos]) hτ0
                    have hV : 1/2 < ℓ z t := by linarith only [h, hexp, hlt, hτ]
                    constructor
                    · rcases eq_or_lt_of_le ht0 with h0 | h0
                      · subst h0
                        rw [hℓ] at hV; nlinarith only [hV, sq_nonneg (z-1)]
                      · exact h0
                    · rcases eq_or_lt_of_le ht1 with h0 | h0
                      · subst h0
                        rw [hℓ] at hV; nlinarith only [hV, sq_nonneg z]
                      · exact h0
                  have foct : ∀ z t, 0 ≤ z → 0 < t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) →
                      2*t*(1+a*z)^2 = (1+a*z)^2 - z := by
                    intro z t hz ht0 ht1 hmax
                    obtain ⟨u, hu⟩ : ∃ u, u = 1 + a*z := ⟨_, rfl⟩
                    rw [← hu]
                    have hu1 : 1 ≤ u := by have := mul_nonneg ha0 hz; linarith only [this, hu]
                    have hu2 : 0 < u^2 := pow_pos (lt_of_lt_of_le one_pos hu1) 2
                    have hℓu : ∀ s, ℓ z s = z - z^2/2 + s*(u^2 - z) - s^2*u^2 := by
                      intro s; rw [hℓ, ← hu]; ring
                    rcases le_or_gt 0 (u^2 - z) with hb | hb
                    · obtain ⟨tv, htv0, htv⟩ : ∃ tv, 0 ≤ tv ∧ tv * (2*u^2) = u^2 - z :=
                        ⟨_, div_nonneg hb (mul_pos two_pos hu2).le, div_mul_cancel₀ _ (mul_pos two_pos hu2).ne'⟩
                      have htv1 : tv ≤ 1 := by
                        by_contra hc; push Not at hc
                        have : 1 * (2*u^2) < tv * (2*u^2) := mul_lt_mul_of_pos_right hc (mul_pos two_pos hu2)
                        linarith only [this, htv, hz, hu2]
                      have h := hmax z tv hz htv0 htv1
                      rw [hℓu, hℓu] at h
                      have iden : (z - z^2/2 + tv*(u^2 - z) - tv^2*u^2) - (z - z^2/2 + t*(u^2 - z) - t^2*u^2) =
                          u^2 * (t - tv)^2 := by
                        linear_combination (t - tv) * htv
                      have h2 : u^2 * (t - tv)^2 ≤ 0 := by linarith only [h, iden]
                      have h3 : (t - tv)^2 ≤ 0 := by
                        by_contra hc; push Not at hc
                        have := mul_pos hu2 hc
                        linarith only [this, h2]
                      have h4 : t = tv := by
                        have := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h3 (sq_nonneg _))
                        linarith only [this]
                      rw [h4]; linear_combination htv
                    · have h := hmax z 0 hz le_rfl zero_le_one
                      rw [hℓu, hℓu] at h
                      have h1 := mul_neg_of_pos_of_neg ht0 hb
                      have h2 := mul_pos (pow_pos ht0 2) hu2
                      linarith only [h, h1, h2]
                  have focs : 0 < a → a^2 < 2 → ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) →
                      0 < z ∧ 8 * (ℓ z t - f z t) * (1+a*z)^2 =
                        (1+a*z)^4 + 2*z*(1+a*z)^2 + 5*z^2 - 4*z^2*(1+a*z)^2 ∧
                      2*(1+a*z)^3*z = ((1+a*z)^2+z)*(1+a*(1+a*z)^2) := by
                    intro hapos ha2 z t hz ht0 ht1 hmax
                    obtain ⟨hti0, hti1⟩ := inter hapos z t hz ht0 ht1 hmax
                    have hfz := focz ha2 z t hz ht0 ht1 hmax
                    have hft := foct z t hz hti0 ht1 hmax
                    obtain ⟨u, hu⟩ : ∃ u, u = 1 + a*z := ⟨_, rfl⟩
                    rw [← hu] at hft ⊢
                    have hu1 : 1 ≤ u := by have := mul_nonneg ha0 hz; linarith only [this, hu]
                    have h1 : z = (1-t)*(1+2*a*t*u) := by rw [hu]; linear_combination hfz
                    have h2 : 2*u^2*(1-t) = u^2 + z := by linear_combination -hft
                    refine ⟨?_, ?_, ?_⟩
                    · rw [h1]
                      apply mul_pos (by linarith only [hti1])
                      have := mul_nonneg (mul_nonneg hapos.le hti0.le) (by linarith only [hu1] : (0:ℝ) ≤ u)
                      linarith only [this]
                    · rw [hℓ, hf, ← hu]
                      linear_combination (-3*(2*t*u^2) + u^2 - 5*z) * hft
                    · linear_combination 2*u^3*h1 + u*(1+2*a*t*u)*h2 + a*(u^2+z)*hft + (u^2+z)*hu
                  have sign1 : a ≤ 23/50 → ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) → f z t < ℓ z t := by
                    intro ha46 z t hz ht0 ht1 hmax
                    have ha2 : a^2 < 2 := by
                      have := mul_self_le_mul_self ha0 ha46
                      linarith only [this, sq a]
                    rcases eq_or_lt_of_le ha0 with h0 | hapos
                    · have hfz := focz ha2 z t hz ht0 ht1 hmax
                      have hV := hmax 1 0 zero_le_one le_rfl zero_le_one
                      rw [hℓ, hℓ] at hV
                      rw [hℓ, hf]
                      rw [← h0] at hfz hV ⊢
                      have hz' : z = 1 - t := by linarith only [hfz]
                      subst hz'
                      have e1 : (1 - t) * (1 - t) + t * (1 - t) * (1 + 0 * (1 - t)) ^ 2 - (1 - t) ^ 2 / 2 = 1/2 - t^2/2 := by ring
                      have e2 : t * (1 - t) + t ^ 2 * (1 + 0 * (1 - t)) ^ 2 / 2 = t - t^2/2 := by ring
                      have e3 : (1 - 0) * 1 + 0 * (1 - 0) * (1 + 0 * 1) ^ 2 - (1:ℝ) ^ 2 / 2 = 1/2 := by ring
                      rw [e1, e2]; rw [e1, e3] at hV
                      have : t^2 = 0 := le_antisymm (by linarith only [hV]) (sq_nonneg t)
                      have : t = 0 := (pow_eq_zero_iff two_ne_zero).mp this
                      subst this; norm_num
                    · obtain ⟨hzpos, hK, hG⟩ := focs hapos ha2 z t hz ht0 ht1 hmax
                      obtain ⟨u, hu⟩ : ∃ u, u = 1 + a*z := ⟨_, rfl⟩
                      rw [← hu] at hK hG
                      have hu1 : 1 ≤ u := by have := mul_nonneg ha0 hz; linarith only [this, hu]
                      have hz2 : z*(2*u^3-1) = a*u^4 + u^3 := by linear_combination hG - u^2 * hu
                      have hGa : (u-1)*(2*u^3-1) = a*(a*u^4 + u^3) := by linear_combination a * hz2 + (2*u^3-1)*hu
                      have hu4 : 0 ≤ u^4 := pow_nonneg (le_trans zero_le_one hu1) 4
                      have hu3' : 0 ≤ u^3 := pow_nonneg (le_trans zero_le_one hu1) 3
                      have h4 : a*u^4 + u^3 ≤ 23/50*u^4 + u^3 := by
                        have := mul_le_mul_of_nonneg_right ha46 hu4
                        linarith only [this]
                      have hb : a*(a*u^4+u^3) ≤ 23/50*(23/50*u^4+u^3) :=
                        mul_le_mul ha46 h4 (add_nonneg (mul_nonneg ha0 hu4) hu3') (le_trans ha0 ha46)
                      have hu2 : u ≤ 2 := by
                        by_contra hc; push Not at hc
                        obtain ⟨v, hv⟩ : ∃ v, u = v + 2 := ⟨u - 2, by ring⟩
                        have hv0 : 0 < v := by linarith only [hv, hc]
                        have e : (u-1)*(2*u^3-1) - 23/50*(23/50*u^4+u^3) =
                            (79344 + 267088*v + 281616*v^2 + 118472*v^3 + 17884*v^4)/10000 := by
                          rw [hv]; ring
                        have h1 := pow_pos hv0 2
                        have h2 := pow_pos hv0 3
                        have h3 := pow_pos hv0 4
                        linarith only [e, h1, h2, h3, hv0, hGa, hb]
                      obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := ⟨u - 1, by ring⟩
                      have hv0 : 0 ≤ v := by linarith only [hv, hu1]
                      have hv1 : v ≤ 1 := by linarith only [hv, hu2]
                      have hz16 : z ≤ 8/5 := by
                        have hv2 := pow_nonneg hv0 2
                        have hv3 := pow_nonneg hv0 3
                        have h3 : 0 < 2*u^3 - 1 := by
                          have e : 2*u^3 - 1 = 1 + 6*v + 6*v^2 + 2*v^3 := by rw [hv]; ring
                          linarith only [e, hv0, hv2, hv3]
                        have h5 : 23/50*u^4 + u^3 ≤ 8/5*(2*u^3-1) := by
                          have e : 8/5*(2*u^3-1) - (23/50*u^4 + u^3) =
                              (14 + 476*v + 384*v^2 + 36*v^3 - 46*v^4)/100 := by
                            rw [hv]; ring
                          have h6 : v^4 ≤ v^3 := by
                            have := mul_le_mul_of_nonneg_left hv1 (pow_nonneg hv0 3)
                            have e : v^4 = v^3*v := by ring
                            linarith only [this, e]
                          have h7 : v^3 ≤ v^2 := by
                            have := mul_le_mul_of_nonneg_left hv1 (pow_nonneg hv0 2)
                            have e : v^3 = v^2*v := by ring
                            linarith only [this, e]
                          linarith only [e, h6, h7, hv0, hv2, hv3]
                        by_contra hc; push Not at hc
                        have := mul_pos (by linarith only [hc] : (0:ℝ) < z - 8/5) h3
                        have e2 : (z - 8/5)*(2*u^3-1) = z*(2*u^3-1) - 8/5*(2*u^3-1) := by ring
                        linarith only [this, e2, hz2, h4, h5]
                      have hKpos : 0 < u^4 + 2*z*u^2 + 5*z^2 - 4*z^2*u^2 := by
                        have e : u^4 + 2*z*u^2 + 5*z^2 - 4*z^2*u^2 =
                            (u^2 - 11/5*z)^2 + 4/25*z^2 + 4*(z*u^2*(8/5-z)) := by ring
                        have h1 : 0 ≤ z*u^2*(8/5-z) :=
                          mul_nonneg (mul_nonneg hz (sq_nonneg u)) (by linarith only [hz16])
                        have h2 := sq_nonneg (u^2 - 11/5*z)
                        have h3 := pow_pos hzpos 2
                        linarith only [e, h1, h2, h3]
                      have hu2pos : 0 < u^2 := pow_pos (lt_of_lt_of_le one_pos hu1) 2
                      by_contra hc; push Not at hc
                      have := mul_nonneg (by linarith only [hc] : (0:ℝ) ≤ f z t - ℓ z t) hu2pos.le
                      have e3 : 8 * (ℓ z t - f z t) * u^2 = -8 * ((f z t - ℓ z t) * u^2) := by ring
                      linarith only [this, e3, hK, hKpos]
                  have sign2 : 1 ≤ a → a ≤ 27/25 → ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) → ℓ z t < f z t := by
                    intro ha1 ha108 z t hz ht0 ht1 hmax
                    have ha2 : a^2 < 2 := by
                      have := mul_self_le_mul_self ha0 ha108
                      linarith only [this, sq a]
                    have hapos : 0 < a := by linarith only [ha1]
                    obtain ⟨hzpos, hK, hG⟩ := focs hapos ha2 z t hz ht0 ht1 hmax
                    obtain ⟨u, hu⟩ : ∃ u, u = 1 + a*z := ⟨_, rfl⟩
                    rw [← hu] at hK hG
                    have hu1 : 1 < u := by have := mul_pos hapos hzpos; linarith only [this, hu]
                    have hz2 : z*(2*u^3-1) = a*u^4 + u^3 := by linear_combination hG - u^2 * hu
                    have hGa : (u-1)*(2*u^3-1) = a*(a*u^4 + u^3) := by linear_combination a * hz2 + (2*u^3-1)*hu
                    have hu4 : 0 ≤ u^4 := pow_nonneg (le_trans zero_le_one hu1.le) 4
                    have hu3' : 0 < u^3 := pow_pos (lt_trans one_pos hu1) 3
                    have h4 : 1*u^4+u^3 ≤ a*u^4+u^3 := by
                      have := mul_le_mul_of_nonneg_right ha1 hu4
                      linarith only [this]
                    have hb : 1*(1*u^4+u^3) ≤ a*(a*u^4+u^3) :=
                      mul_le_mul ha1 h4 (add_nonneg (mul_nonneg zero_le_one hu4) hu3'.le) (by linarith only [ha1])
                    have hu3 : 3 < u := by
                      by_contra hc; push Not at hc
                      have e : (u-1)*(2*u^3-1) - 1*(1*u^4+u^3) = -(u^3*(3-u)) - (u - 1) := by ring
                      have := mul_nonneg hu3'.le (by linarith only [hc] : (0:ℝ) ≤ 3 - u)
                      linarith only [this, e, hGa, hb, hu1]
                    have hH : a^2 * (u^4 + 2*z*u^2 + 5*z^2 - 4*z^2*u^2) =
                        (u-1)*(2*u^3-1) - a*u^3 + 2*a*u^2*(u-1) + 5*(u-1)^2 - 4*(u-1)^2*u^2 := by
                      linear_combination (-1:ℝ)*hGa - (2*a*u^2 + (5-4*u^2)*(a*z+u-1)) * hu
                    have hHneg : (u-1)*(2*u^3-1) - a*u^3 + 2*a*u^2*(u-1) + 5*(u-1)^2 - 4*(u-1)^2*u^2 < 0 := by
                      obtain ⟨v, hv⟩ : ∃ v, u = v + 3 := ⟨u - 3, by ring⟩
                      have hv0 : 0 < v := by linarith only [hv, hu3]
                      have e1 : (u-1)*(2*u^3-1) - a*u^3 + 2*a*u^2*(u-1) + 5*(u-1)^2 - 4*(u-1)^2*u^2 =
                          (-18 - 59*v - 53*v^2 - 18*v^3 - 2*v^4) + a*(u^2*(u-2)) := by
                        rw [hv]; ring
                      have e2 : u^2*(u-2) = 9 + 15*v + 7*v^2 + v^3 := by rw [hv]; ring
                      have h2 := pow_pos hv0 2
                      have h3 := pow_pos hv0 3
                      have h4 := pow_pos hv0 4
                      have h1 : a*(u^2*(u-2)) ≤ 27/25*(u^2*(u-2)) :=
                        mul_le_mul_of_nonneg_right ha108 (mul_nonneg (sq_nonneg u) (by linarith only [hu3]))
                      linarith only [e1, e2, h1, h2, h3, h4, hv0]
                    have hKneg : u^4 + 2*z*u^2 + 5*z^2 - 4*z^2*u^2 < 0 := by
                      by_contra hc; push Not at hc
                      have : 0 ≤ a^2 * (u^4 + 2*z*u^2 + 5*z^2 - 4*z^2*u^2) := mul_nonneg (sq_nonneg a) hc
                      linarith only [this, hH, hHneg]
                    have hu2pos : 0 < u^2 := pow_pos (lt_trans one_pos hu1) 2
                    by_contra hc; push Not at hc
                    have := mul_nonneg (by linarith only [hc] : (0:ℝ) ≤ ℓ z t - f z t) hu2pos.le
                    have e3 : 8 * (ℓ z t - f z t) * u^2 = 8 * ((ℓ z t - f z t) * u^2) := by ring
                    linarith only [this, e3, hK, hKneg]
                  obtain ⟨k, hk⟩ : ∃ k, k = r * μ := ⟨_, rfl⟩
                  have hk0 : 0 < k := by rw [hk]; exact mul_pos hr hμ
                  have hk2 : 0 < k^2 := pow_pos hk0 2
                  have brM : ∀ s, (Supplement.NoRiskM.game μ α r).IsFollowerStrategy s → ∀ p : ℝ × ℝ,
                      p ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible → s p () = p.2*μ*(1+α*p.1) := by
                    intro s hs p hp
                    obtain ⟨hmem, hbest⟩ := hs p hp () (Set.mem_univ _)
                    obtain ⟨hx, hw0, hw1⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ r := hp
                    have h2 := hbest (p.2*μ*(1+α*p.1)) (show (0:ℝ) ≤ p.2*μ*(1+α*p.1) from mul_nonneg (mul_nonneg hw0 hμ.le) (add_nonneg zero_le_one (mul_nonneg hα hx)))
                    change p.2 * Supplement.uncappedDemand μ α p.1 (p.2*μ*(1+α*p.1)) - 1/2*(p.2*μ*(1+α*p.1))^2 ≤
                      p.2 * Supplement.uncappedDemand μ α p.1 (s p ()) - 1/2*(s p ())^2 at h2
                    simp only [Supplement.uncappedDemand] at h2
                    have e : p.2 * (μ * (p.1 + p.2*μ*(1+α*p.1) + α * p.1 * (p.2*μ*(1+α*p.1)))) -
                        1/2*(p.2*μ*(1+α*p.1))^2 - (p.2 * (μ * (p.1 + s p () + α * p.1 * s p ())) - 1/2*(s p ())^2)
                        = 1/2 * (s p () - p.2*μ*(1+α*p.1))^2 := by ring
                    have hsq : (s p () - p.2*μ*(1+α*p.1))^2 ≤ 0 := by linarith only [e, h2]
                    have := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
                    linarith only [this]
                  have brS : ∀ s, (Supplement.NoRiskS.game μ α r).IsFollowerStrategy s → ∀ p : ℝ × ℝ,
                      p ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible → s p () = (r-p.2)*μ*(1+α*p.1) := by
                    intro s hs p hp
                    obtain ⟨hmem, hbest⟩ := hs p hp () (Set.mem_univ _)
                    obtain ⟨hx, hw0, hw1⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ r := hp
                    have hrw : 0 ≤ r - p.2 := by linarith only [hw1]
                    have h2 := hbest ((r-p.2)*μ*(1+α*p.1)) (show (0:ℝ) ≤ (r-p.2)*μ*(1+α*p.1) from mul_nonneg (mul_nonneg hrw hμ.le) (add_nonneg zero_le_one (mul_nonneg hα hx)))
                    change (r - p.2) * Supplement.uncappedDemand μ α ((r-p.2)*μ*(1+α*p.1)) p.1
                        - 1/2*((r-p.2)*μ*(1+α*p.1))^2 ≤
                      (r - p.2) * Supplement.uncappedDemand μ α (s p ()) p.1 - 1/2*(s p ())^2 at h2
                    simp only [Supplement.uncappedDemand] at h2
                    have e : (r - p.2) * (μ * ((r-p.2)*μ*(1+α*p.1) + p.1 + α * ((r-p.2)*μ*(1+α*p.1)) * p.1)) -
                        1/2*((r-p.2)*μ*(1+α*p.1))^2 - ((r - p.2) * (μ * (s p () + p.1 + α * s p () * p.1)) - 1/2*(s p ())^2)
                        = 1/2 * (s p () - (r-p.2)*μ*(1+α*p.1))^2 := by ring
                    have hsq : (s p () - (r-p.2)*μ*(1+α*p.1))^2 ≤ 0 := by linarith only [e, h2]
                    have := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
                    linarith only [this]
                  have feasM : ∀ z t : ℝ, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (k*z, r*t) ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible := by
                    intro z t hz ht0 ht1
                    refine ⟨mul_nonneg hk0.le hz, mul_nonneg hr.le ht0, ?_⟩
                    show r * t ≤ r
                    nlinarith only [hr, ht1]
                  have feasS : ∀ z t : ℝ, 0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (k*z, r*(1-t)) ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible := by
                    intro z t hz ht0 ht1
                    refine ⟨mul_nonneg hk0.le hz, mul_nonneg hr.le (by linarith only [ht1]), ?_⟩
                    show r * (1-t) ≤ r
                    nlinarith only [hr, ht0]
                  have convM : ∀ s, (Supplement.NoRiskM.game μ α r).IsFollowerStrategy s → ∀ z t : ℝ,
                      0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (Supplement.NoRiskM.game μ α r).leaderPayoff (k*z, r*t) (s (k*z, r*t)) = k^2 * ℓ z t ∧
                      (Supplement.NoRiskM.game μ α r).followerPayoff (k*z, r*t) () (s (k*z, r*t) ()) =
                        k^2 * f z t := by
                    intro s hs z t hz ht0 ht1
                    have h := brM s hs _ (feasM z t hz ht0 ht1)
                    constructor
                    · change (r - r*t) * Supplement.uncappedDemand μ α (k*z) (s (k*z, r*t) ()) - 1/2*(k*z)^2 = _
                      rw [h, hℓ]; simp only [Supplement.uncappedDemand]; rw [hk, ha]; ring
                    · change (r*t) * Supplement.uncappedDemand μ α (k*z) (s (k*z, r*t) ()) - 1/2*(s (k*z, r*t) ())^2 = _
                      rw [h, hf]; simp only [Supplement.uncappedDemand]; rw [hk, ha]; ring
                  have convS : ∀ s, (Supplement.NoRiskS.game μ α r).IsFollowerStrategy s → ∀ z t : ℝ,
                      0 ≤ z → 0 ≤ t → t ≤ 1 →
                      (Supplement.NoRiskS.game μ α r).leaderPayoff (k*z, r*(1-t)) (s (k*z, r*(1-t))) = k^2 * ℓ z t ∧
                      (Supplement.NoRiskS.game μ α r).followerPayoff (k*z, r*(1-t)) () (s (k*z, r*(1-t)) ()) =
                        k^2 * f z t := by
                    intro s hs z t hz ht0 ht1
                    have h := brS s hs _ (feasS z t hz ht0 ht1)
                    constructor
                    · change (r*(1-t)) * Supplement.uncappedDemand μ α (s (k*z, r*(1-t)) ()) (k*z) - 1/2*(k*z)^2 = _
                      rw [h, hℓ]; simp only [Supplement.uncappedDemand]; rw [hk, ha]; ring
                    · change (r - r*(1-t)) * Supplement.uncappedDemand μ α (s (k*z, r*(1-t)) ()) (k*z)
                        - 1/2*(s (k*z, r*(1-t)) ())^2 = _
                      rw [h, hf]; simp only [Supplement.uncappedDemand]; rw [hk, ha]; ring
                  -- representation of feasible points
                  have repM : ∀ p : ℝ × ℝ, p ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible →
                      ∃ z t, 0 ≤ z ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = (k*z, r*t) := by
                    intro p hp
                    obtain ⟨hx, hw0, hw1⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ r := hp
                    refine ⟨p.1/k, p.2/r, div_nonneg hx hk0.le, div_nonneg hw0 hr.le,
                      (div_le_one hr).2 hw1, ?_⟩
                    exact Prod.ext (mul_div_cancel₀ _ hk0.ne').symm (mul_div_cancel₀ _ hr.ne').symm
                  have repS : ∀ p : ℝ × ℝ, p ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible →
                      ∃ z t, 0 ≤ z ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = (k*z, r*(1-t)) := by
                    intro p hp
                    obtain ⟨hx, hw0, hw1⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ r := hp
                    have h1 : p.2/r ≤ 1 := (div_le_one hr).2 hw1
                    refine ⟨p.1/k, 1 - p.2/r, div_nonneg hx hk0.le, by linarith only [h1],
                      by linarith only [div_nonneg hw0 hr.le], ?_⟩
                    have e2 : r*(1 - (1 - p.2/r)) = p.2 := by rw [sub_sub_cancel]; exact mul_div_cancel₀ _ hr.ne'
                    exact Prod.ext (mul_div_cancel₀ _ hk0.ne').symm e2.symm
                  -- equilibrium reduction
                  have eqred : a^2 < 2 → ∀ (sM sS : ℝ × ℝ → Unit → ℝ) (xM wM xS wS : ℝ),
                      (Supplement.NoRiskM.game μ α r).IsEquilibrium sM (xM, wM) →
                      (Supplement.NoRiskS.game μ α r).IsEquilibrium sS (xS, wS) →
                      ∃ z t, 0 ≤ z ∧ 0 ≤ t ∧ t ≤ 1 ∧
                        (∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z t) ∧
                        (Supplement.NoRiskM.game μ α r).leaderPayoff (xM, wM) (sM (xM, wM)) = k^2 * ℓ z t ∧
                        (Supplement.NoRiskS.game μ α r).followerPayoff (xS, wS) () (sS (xS, wS) ()) = k^2 * f z t ∧
                        (Supplement.NoRiskS.game μ α r).leaderPayoff (xS, wS) (sS (xS, wS)) = k^2 * ℓ z t ∧
                        (Supplement.NoRiskM.game μ α r).followerPayoff (xM, wM) () (sM (xM, wM) ()) = k^2 * f z t := by
                    intro ha2 sM sS xM wM xS wS hM hS
                    obtain ⟨hsM, hfM, hoM⟩ := hM
                    obtain ⟨hsS, hfS, hoS⟩ := hS
                    obtain ⟨z1, t1, hz1, ht10, ht11, hp1⟩ := repM _ hfM
                    obtain ⟨z2, t2, hz2, ht20, ht21, hp2⟩ := repS _ hfS
                    rw [hp1] at hoM ⊢
                    rw [hp2] at hoS ⊢
                    have hm1 : ∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z1 t1 := by
                      intro z' t' hz' ht0' ht1'
                      have h := hoM _ (feasM z' t' hz' ht0' ht1')
                      rw [(convM sM hsM z' t' hz' ht0' ht1').1, (convM sM hsM z1 t1 hz1 ht10 ht11).1] at h
                      exact le_of_mul_le_mul_left h hk2
                    have hm2 : ∀ z' t', 0 ≤ z' → 0 ≤ t' → t' ≤ 1 → ℓ z' t' ≤ ℓ z2 t2 := by
                      intro z' t' hz' ht0' ht1'
                      have h := hoS _ (feasS z' t' hz' ht0' ht1')
                      rw [(convS sS hsS z' t' hz' ht0' ht1').1, (convS sS hsS z2 t2 hz2 ht20 ht21).1] at h
                      exact le_of_mul_le_mul_left h hk2
                    obtain ⟨hz, ht⟩ := uniq ha2 z1 t1 z2 t2 hz1 ht10 ht11 hm1 hz2 ht20 ht21 hm2
                    subst hz ht
                    exact ⟨z1, t1, hz1, ht10, ht11, hm1, (convM sM hsM z1 t1 hz1 ht10 ht11).1,
                      (convS sS hsS z1 t1 hz1 ht10 ht11).2, (convS sS hsS z1 t1 hz1 ht10 ht11).1,
                      (convM sM hsM z1 t1 hz1 ht10 ht11).2⟩
                  refine ⟨?_, ?_, ?_⟩
                  · intro sM sS xM wM xS wS hM hS h46
                    rw [← ha] at h46
                    have h46' : a ≤ 23/50 := le_trans h46 (by norm_num)
                    have ha2 : a^2 < 2 := by
                      have := mul_self_le_mul_self ha0 h46'
                      linarith only [this, sq a]
                    obtain ⟨z, t, hz, ht0, ht1, hm, e1, e2, e3, e4⟩ := eqred ha2 sM sS xM wM xS wS hM hS
                    rw [e1, e2, e3, e4]
                    refine ⟨rfl, ?_⟩
                    have := sign1 h46' z t hz ht0 ht1 hm
                    have := mul_lt_mul_of_pos_left this hk2
                    linarith only [this]
                  · intro sM sS xM wM xS wS hM hS h1 h108
                    rw [← ha] at h1 h108
                    have h108' : a ≤ 27/25 := le_trans h108 (by norm_num)
                    have ha2 : a^2 < 2 := by
                      have := mul_self_le_mul_self ha0 h108'
                      linarith only [this, sq a]
                    obtain ⟨z, t, hz, ht0, ht1, hm, e1, e2, e3, e4⟩ := eqred ha2 sM sS xM wM xS wS hM hS
                    rw [e1, e2, e3, e4]
                    refine ⟨rfl, ?_⟩
                    have := sign2 h1 h108' z t hz ht0 ht1 hm
                    have := mul_lt_mul_of_pos_left this hk2
                    linarith only [this]
                  · intro hsq sM sS hsM hsS
                    rw [← ha] at hsq
                    have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
                    have ha2 : 2 ≤ a^2 := by
                      have := pow_le_pow_left₀ hs2.le hsq 2
                      rwa [Real.sq_sqrt zero_le_two] at this
                    have hapos : 0 < a := lt_of_lt_of_le hs2 hsq
                    -- value along t = 1/2 grows
                    have grow : ∀ Z, 0 ≤ Z → Z/2 ≤ ℓ Z (1/2) := by
                      intro Z hZ
                      rw [hℓ]
                      have h1 : 0 ≤ a*Z := mul_nonneg ha0 hZ
                      have h2 : 2*Z^2 ≤ a^2*Z^2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg Z)
                      nlinarith only [h1, h2]
                    have big : ∀ y : ℝ, ∃ Z, 0 ≤ Z ∧ y < k^2 * ℓ Z (1/2) := by
                      intro y
                      obtain ⟨W, hW0, hW⟩ : ∃ W : ℝ, 0 ≤ W ∧ W * k^2 = |y| + 1 :=
                        ⟨_, div_nonneg (add_nonneg (abs_nonneg y) zero_le_one) hk2.le, div_mul_cancel₀ _ hk2.ne'⟩
                      refine ⟨2*W, mul_nonneg zero_le_two hW0, ?_⟩
                      have h := grow (2*W) (mul_nonneg zero_le_two hW0)
                      have h2 := mul_le_mul_of_nonneg_left h hk2.le
                      have e : k^2 * (2*W/2) = |y| + 1 := by rw [← hW]; ring
                      have := le_abs_self y
                      linarith only [h2, e, this]
                    have h8 : (0:ℝ) < 8*a^2 := mul_pos (by norm_num) (pow_pos hapos 2)
                    obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, 0 < τ ∧ τ * (8*a^2) = 1 :=
                      ⟨1/(8*a^2), div_pos one_pos h8, div_mul_cancel₀ _ h8.ne'⟩
                    have tendl : ∀ z t, 0 ≤ z → 0 ≤ t → t ≤ 1 → 1 + 2*τ < ℓ z t →
                        τ * (ℓ z t - 1/2) / 2 ≤ f z t := by
                      intro z t hz ht0 ht1 hl
                      rw [hℓ] at hl ⊢
                      rw [hf]
                      have hu2 : (1+a*z)^2 ≤ 2 + 2*a^2*z^2 := by nlinarith only [sq_nonneg (1 - a*z)]
                      have htτ : τ < t := by
                        by_contra hc; push Not at hc
                        have h1 : t*(1+a*z)^2 ≤ τ*(2 + 2*a^2*z^2) := mul_le_mul hc hu2 (sq_nonneg _) hτ0.le
                        have h2 : τ*(2+2*a^2*z^2) = 2*τ + z^2/4 := by linear_combination (z^2/4) * hτ
                        have h3 : 0 ≤ t*z := mul_nonneg ht0 hz
                        have h4 : 0 ≤ t^2*(1+a*z)^2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
                        have h5 := sq_nonneg (z - 2)
                        nlinarith only [hl, h1, h2, h3, h4, h5]
                      have g0 : 0 ≤ t*(1+a*z)^2 := mul_nonneg ht0 (sq_nonneg _)
                      have g1 : τ * (t*(1+a*z)^2) ≤ t * (t*(1+a*z)^2) := mul_le_mul_of_nonneg_right htτ.le g0
                      have g3 : (1-t)*z + t*(1-t)*(1+a*z)^2 - z^2/2 - 1/2 ≤ t*(1+a*z)^2 := by
                        nlinarith only [sq_nonneg (z-1), mul_nonneg ht0 hz, mul_nonneg ht0 g0]
                      have g4 := mul_le_mul_of_nonneg_left g3 hτ0.le
                      have g5 : 0 ≤ t*z := mul_nonneg ht0 hz
                      nlinarith only [g1, g4, g5]
                    have h12a : (0:ℝ) ≤ 1/2 := one_half_pos.le
                    have h12b : (1/2:ℝ) ≤ 1 := one_half_lt_one.le
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · have hI : ∀ y : ℝ, ∃ i : {a // a ∈ (Supplement.NoRiskM.game μ α r).leaderFeasible},
                          y < (Supplement.NoRiskM.game μ α r).leaderPayoff i.1 (sM i.1) := by
                        intro y
                        obtain ⟨Z, hZ, hy⟩ := big y
                        have hc := (convM sM hsM Z (1/2) hZ h12a h12b).1
                        exact ⟨⟨(k*Z, r*(1/2)), feasM Z (1/2) hZ h12a h12b⟩, lt_of_lt_of_eq hy hc.symm⟩
                      refine iSup_eq_top.2 fun b hb => ?_
                      induction b using EReal.rec with
                      | bot => obtain ⟨i, _⟩ := hI 0; exact ⟨i, EReal.bot_lt_coe _⟩
                      | coe y => obtain ⟨i, hi⟩ := hI y; exact ⟨i, EReal.coe_lt_coe_iff.2 hi⟩
                      | top => exact absurd hb (lt_irrefl _)
                    · have hI : ∀ y : ℝ, ∃ i : {a // a ∈ (Supplement.NoRiskS.game μ α r).leaderFeasible},
                          y < (Supplement.NoRiskS.game μ α r).leaderPayoff i.1 (sS i.1) := by
                        intro y
                        obtain ⟨Z, hZ, hy⟩ := big y
                        have hc := (convS sS hsS Z (1/2) hZ h12a h12b).1
                        exact ⟨⟨(k*Z, r*(1-1/2)), feasS Z (1/2) hZ h12a h12b⟩, lt_of_lt_of_eq hy hc.symm⟩
                      refine iSup_eq_top.2 fun b hb => ?_
                      induction b using EReal.rec with
                      | bot => obtain ⟨i, _⟩ := hI 0; exact ⟨i, EReal.bot_lt_coe _⟩
                      | coe y => obtain ⟨i, hi⟩ := hI y; exact ⟨i, EReal.coe_lt_coe_iff.2 hi⟩
                      | top => exact absurd hb (lt_irrefl _)
                    · intro u hu hL
                      have hev : ∀ᶠ n in atTop, τ/2 * (Supplement.NoRiskM.game μ α r).leaderPayoff (u n) (sM (u n))
                          + (-(τ*k^2/4)) ≤ (Supplement.NoRiskM.game μ α r).followerPayoff (u n) () (sM (u n) ()) := by
                        filter_upwards [hL.eventually_gt_atTop (k^2*(1+2*τ))] with n hn
                        obtain ⟨z, t, hz, ht0, ht1, hp⟩ := repM _ (hu n)
                        rw [hp] at hn ⊢
                        rw [(convM sM hsM z t hz ht0 ht1).1] at hn ⊢
                        rw [(convM sM hsM z t hz ht0 ht1).2]
                        have hl : 1 + 2*τ < ℓ z t := lt_of_mul_lt_mul_left hn hk2.le
                        have h := mul_le_mul_of_nonneg_left (tendl z t hz ht0 ht1 hl) hk2.le
                        have e : k^2 * (τ * (ℓ z t - 1/2) / 2) = τ/2 * (k^2 * ℓ z t) + (-(τ*k^2/4)) := by ring
                        linarith only [h, e]
                      refine tendsto_atTop_mono' atTop hev ?_
                      exact tendsto_atTop_add_const_right atTop (-(τ*k^2/4))
                        (Tendsto.const_mul_atTop (half_pos hτ0) hL)
                    · intro u hu hL
                      have hev : ∀ᶠ n in atTop, τ/2 * (Supplement.NoRiskS.game μ α r).leaderPayoff (u n) (sS (u n))
                          + (-(τ*k^2/4)) ≤ (Supplement.NoRiskS.game μ α r).followerPayoff (u n) () (sS (u n) ()) := by
                        filter_upwards [hL.eventually_gt_atTop (k^2*(1+2*τ))] with n hn
                        obtain ⟨z, t, hz, ht0, ht1, hp⟩ := repS _ (hu n)
                        rw [hp] at hn ⊢
                        rw [(convS sS hsS z t hz ht0 ht1).1] at hn ⊢
                        rw [(convS sS hsS z t hz ht0 ht1).2]
                        have hl : 1 + 2*τ < ℓ z t := lt_of_mul_lt_mul_left hn hk2.le
                        have h := mul_le_mul_of_nonneg_left (tendl z t hz ht0 ht1 hl) hk2.le
                        have e : k^2 * (τ * (ℓ z t - 1/2) / 2) = τ/2 * (k^2 * ℓ z t) + (-(τ*k^2/4)) := by ring
                        linarith only [h, e]
                      refine tendsto_atTop_mono' atTop hev ?_
                      exact tendsto_atTop_add_const_right atTop (-(τ*k^2/4))
                        (Tendsto.const_mul_atTop (half_pos hτ0) hL)
