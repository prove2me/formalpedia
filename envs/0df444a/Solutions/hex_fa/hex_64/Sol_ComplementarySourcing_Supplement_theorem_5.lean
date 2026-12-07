-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:33:59.614347+00:00
-- url     : https://prove2.me/submissions/67febf17-f5b9-41c1-a440-9456e57e25a3

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_88.hex_74.Def_ComplementarySourcing_Supplement_RecourseM_game
import Definitions.hex_52.hex_23.Def_ComplementarySourcing_Supplement_RecourseS_game

open ComplementarySourcing
open ComplementarySourcing.Supplement

/-- **Theorem 5** (Reversal of First-Mover Disadvantage: Endogenous Selling Price), corrected.
Both firms invest before the risk `ϵ` (Bernoulli on `{0, ϵ₁}`, probability ½ each, §4.2–§4.3)
resolves; the manufacturer then sets the selling price `r` against demand `d − br`, and the
supplier receives the fraction `η` of the price.
1. If `µ > 2√(2b)` (and `0 < η < 1`), the first-mover disadvantage is reversed.
2. Suppose `η = 0.5` and `µ₀ ≤ µ < 2√(2b)`, where `µ₀` is the unique value in `[0, 2√(2b)]` with
   `µ₀² + 2bµ₀ − 8b = 0`, and `(1 + αϵ₁)² < 8b/µ² < αϵ₁(1 + αϵ₁)/((1 + αϵ₁) − √(1 + αϵ₁))`. Then the
   first-mover disadvantage is reversed.
"Reversed" is `π^M_m > π^S_m ∧ π^S_s > π^M_s`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), Theorem 5, p.23 (PDF 23); proof p.A14 (PDF 42), Lemma A5 and Proposition A7, pp.A24–A25
(PDF 52–53).

**Formalization Note.** The conclusion holds for every equilibrium `(sM, xM)` of the
manufacturer-first model and `(sS, xS)` of the supplier-first model, law `![ϵ₁, 0]`, `![½, ½]`.
Part 1 is printed for every `η ∈ [0, 1]`; at `η = 0` (and `η = 1`) one firm earns nothing, both
orders have the other firm fill demand alone, and the two firms' profits coincide across orders, so
the strict reversal fails; part 1 here assumes `0 < η < 1`. `µ₀` is a binder pinned by the
printed conditions, which determine it uniquely for `b > 0`. `0 < ϵ₁` is the reading of the
two-point support (`ϵ₀ > 0`). -/
theorem solution {μ α b η ε₁ xM xS : ℝ} {sM sS : ℝ → Unit → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hb : 0 < b) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hε₁ : 0 < ε₁)
    (hM : (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).IsEquilibrium sM xM)
    (hS : (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).IsEquilibrium sS xS) :
    (2 * Real.sqrt (2 * b) < μ → 0 < η → η < 1 →
      (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) >
          (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
            (sS xS ()) ∧
        (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) >
          (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
            (sM xM ())) ∧
    (∀ μ₀ : ℝ, η = 0.5 →
      0 ≤ μ₀ → μ₀ ≤ 2 * Real.sqrt (2 * b) → μ₀ ^ 2 + 2 * b * μ₀ - 8 * b = 0 →
      μ₀ ≤ μ → μ < 2 * Real.sqrt (2 * b) →
      (1 + α * ε₁) ^ 2 < 8 * b / μ ^ 2 →
      8 * b / μ ^ 2 < α * ε₁ * (1 + α * ε₁) / ((1 + α * ε₁) - Real.sqrt (1 + α * ε₁)) →
        (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) >
            (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
              (sS xS ()) ∧
          (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) >
            (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
              (sM xM ())) := by
                obtain ⟨k, hk⟩ : ∃ k : ℝ, k = μ^2/(8*b) := ⟨_, rfl⟩
                have hk0 : 0 < k := by rw [hk]; positivity
                have hsum : ∀ θ a y : ℝ, 0 ≤ a → 0 ≤ y → (∑ i, ![(1:ℝ)/2, 1/2] i * Supplement.recourseRevenue b θ (demand μ α a y (![ε₁, 0] i))) = θ * k * (min (a + y + α*a*y) ε₁)^2 := by
                  intro θ a y ha hy
                  have hu : 0 ≤ a + y + α*a*y := by positivity
                  simp only [Fin.sum_univ_two, Supplement.recourseRevenue, demand, Matrix.cons_val_zero, Matrix.cons_val_one, min_eq_right hu, hk]
                  field_simp
                  ring
                have hsumS : ∀ θ a y : ℝ, 0 ≤ a → 0 ≤ y → (∑ i, ![(1:ℝ)/2, 1/2] i * Supplement.recourseRevenue b θ (demand μ α y a (![ε₁, 0] i))) = θ * k * (min (a + y + α*a*y) ε₁)^2 := by
                  intro θ a y ha hy
                  rw [hsum θ y a hy ha]
                  have : y + a + α*y*a = a + y + α*a*y := by ring
                  rw [this]
                obtain ⟨hMF, hMx, hML⟩ := hM
                obtain ⟨hSF, hSx, hSL⟩ := hS
                have hMx' : 0 ≤ xM := hMx
                have hSx' : 0 ≤ xS := hSx
                have hMF' : ∀ a, 0 ≤ a → 0 ≤ sM a () ∧ ∀ y, 0 ≤ y → (η*k) * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ (η*k) * (min (a + sM a () + α*a*sM a ()) ε₁)^2 - 1/2*(sM a ())^2 := by
                  intro a ha
                  obtain ⟨h1, h2⟩ := hMF a ha () trivial
                  have h1' : 0 ≤ sM a () := h1
                  refine ⟨h1', fun y hy => ?_⟩
                  have h3 := h2 y hy
                  simp only [Supplement.RecourseM.game] at h3
                  rwa [hsum _ _ _ ha hy, hsum _ _ _ ha h1'] at h3
                have hSF' : ∀ a, 0 ≤ a → 0 ≤ sS a () ∧ ∀ y, 0 ≤ y → ((1-η)*k) * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ ((1-η)*k) * (min (a + sS a () + α*a*sS a ()) ε₁)^2 - 1/2*(sS a ())^2 := by
                  intro a ha
                  obtain ⟨h1, h2⟩ := hSF a ha () trivial
                  have h1' : 0 ≤ sS a () := h1
                  refine ⟨h1', fun y hy => ?_⟩
                  have h3 := h2 y hy
                  simp only [Supplement.RecourseS.game] at h3
                  rwa [hsumS _ _ _ ha hy, hsumS _ _ _ ha h1'] at h3
                have eLM : ∀ a, 0 ≤ a → (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff a (sM a) = ((1-η)*k) * (min (a + sM a () + α*a*sM a ()) ε₁)^2 - 1/2*a^2 := by
                  intro a ha
                  simp only [Supplement.RecourseM.game]
                  rw [hsum _ _ _ ha (hMF' a ha).1]
                have eLS : ∀ a, 0 ≤ a → (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff a (sS a) = (η*k) * (min (a + sS a () + α*a*sS a ()) ε₁)^2 - 1/2*a^2 := by
                  intro a ha
                  simp only [Supplement.RecourseS.game]
                  rw [hsumS _ _ _ ha (hSF' a ha).1]
                have eFM : (Supplement.RecourseM.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sM xM ()) = (η*k) * (min (xM + sM xM () + α*xM*sM xM ()) ε₁)^2 - 1/2*(sM xM ())^2 := by
                  simp only [Supplement.RecourseM.game]
                  rw [hsum _ _ _ hMx' (hMF' xM hMx').1]
                have eFS : (Supplement.RecourseS.game μ α b η ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS () (sS xS ()) = ((1-η)*k) * (min (xS + sS xS () + α*xS*sS xS ()) ε₁)^2 - 1/2*(sS xS ())^2 := by
                  simp only [Supplement.RecourseS.game]
                  rw [hsumS _ _ _ hSx' (hSF' xS hSx').1]
                have hML' : ∀ a, 0 ≤ a → ((1-η)*k) * (min (a + sM a () + α*a*sM a ()) ε₁)^2 - 1/2*a^2 ≤ ((1-η)*k) * (min (xM + sM xM () + α*xM*sM xM ()) ε₁)^2 - 1/2*xM^2 := by
                  intro a ha
                  rw [← eLM a ha, ← eLM xM hMx']
                  exact hML a ha
                have hSL' : ∀ a, 0 ≤ a → (η*k) * (min (a + sS a () + α*a*sS a ()) ε₁)^2 - 1/2*a^2 ≤ (η*k) * (min (xS + sS xS () + α*xS*sS xS ()) ε₁)^2 - 1/2*xS^2 := by
                  intro a ha
                  rw [← eLS a ha, ← eLS xS hSx']
                  exact hSL a ha
                rw [eLM xM hMx', eLS xS hSx', eFM, eFS]
                clear eLM eLS eFM eFS hML hSL hMF hSF hsum hsumS
                refine ⟨?_, ?_⟩
                · intro hμb hη0 hη1
                  have hmin : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → 0 ≤ min (a + y + α*a*y) ε₁ ∧ min (a + y + α*a*y) ε₁ ≤ ε₁ := by
                    intro a y ha hy
                    have hu : 0 ≤ a + y + α*a*y := by positivity
                    exact ⟨le_min hu hε₁.le, min_le_right _ _⟩
                  have P1 : ∀ (cL cF : ℝ) (s : ℝ → ℝ) (x : ℝ), 0 < cL → 0 < cF →
                      (∀ a, 0 ≤ a → 0 ≤ s a ∧ ∀ y, 0 ≤ y → cF * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ cF * (min (a + s a + α*a*s a) ε₁)^2 - 1/2*(s a)^2) →
                      0 ≤ x →
                      (∀ a, 0 ≤ a → cL * (min (a + s a + α*a*s a) ε₁)^2 - 1/2*a^2 ≤ cL * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*x^2) →
                      (cL * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*x^2 > (cL - 1/2) * ε₁^2) ∧
                      (cF * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*(s x)^2 < cF * ε₁^2) ∧
                      (1/2 < cF → cL * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*x^2 ≥ cL * ε₁^2 ∧
                        cF * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*(s x)^2 ≤ (cF - 1/2) * ε₁^2) := by
                    intro cL cF s x hcL hcF hF hx hL
                    have hsx := (hF x hx).1
                    obtain ⟨m0, m1⟩ := hmin x (s x) hx hsx
                    set M := min (x + s x + α*x*s x) ε₁ with hM
                    have hB : cL * M^2 - 1/2*x^2 > (cL - 1/2) * ε₁^2 := by
                      have hK : 0 < cL + cF := by linarith
                      obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = ε₁ * cL / (cL + cF) := ⟨_, rfl⟩
                      obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = ε₁ * cF / (cL + cF) := ⟨_, rfl⟩
                      have hKa : a * (cL + cF) = ε₁ * cL := by rw [ha_def]; exact div_mul_cancel₀ _ hK.ne'
                      have hKd : δ * (cL + cF) = ε₁ * cF := by rw [hδ_def]; exact div_mul_cancel₀ _ hK.ne'
                      have ha : 0 ≤ a := by rw [ha_def]; positivity
                      have hδ : 0 ≤ δ := by rw [hδ_def]; positivity
                      have had : a + δ = ε₁ := by
                        have h : (a + δ - ε₁) * (cL + cF) = 0 := by linear_combination hKa + hKd
                        rcases mul_eq_zero.1 h with h | h
                        · linarith
                        · linarith
                      have hβ : 1 ≤ 1 + α * a := by have := mul_nonneg hα ha; linarith
                      obtain ⟨y0, hy0_def⟩ : ∃ y0 : ℝ, y0 = δ / (1 + α * a) := ⟨_, rfl⟩
                      have hy0m : y0 * (1 + α * a) = δ := by rw [hy0_def]; exact div_mul_cancel₀ _ (by linarith)
                      have hy0 : 0 ≤ y0 := by rw [hy0_def]; positivity
                      have hy0d : y0 ≤ δ := by
                        have := mul_nonneg hy0 (mul_nonneg hα ha); linarith
                      have hU0 : a + y0 + α*a*y0 = ε₁ := by linarith
                      have hFa := (hF a ha).2 y0 hy0
                      rw [hU0, min_self] at hFa
                      have hLa := hL a ha
                      obtain ⟨n0, n1⟩ := hmin a (s a) ha (hF a ha).1
                      set Ma := min (a + s a + α*a*s a) ε₁
                      have hsq : 0 ≤ (s a)^2 := sq_nonneg _
                      have key : (cL * δ^2 + cF * a^2) * (cL + cF) = cL * cF * ε₁^2 := by
                        have h : (cL + cF) * ((cL * δ^2 + cF * a^2) * (cL + cF) - cL * cF * ε₁^2) = 0 := by
                          linear_combination cL * (δ * (cL + cF) + ε₁ * cF) * hKd + cF * (a * (cL + cF) + ε₁ * cL) * hKa
                        rcases mul_eq_zero.1 h with h | h
                        · linarith only [h, hK]
                        · linarith only [h]
                      have key2 : cL * δ^2 + cF * a^2 < cF * ε₁^2 := by
                        by_contra hc; push Not at hc
                        have h1 := mul_le_mul_of_nonneg_right hc hK.le
                        have := mul_pos (mul_pos hcF hcF) (pow_pos hε₁ 2)
                        linarith only [h1, this, key]
                      have hy0sq : y0^2 ≤ δ^2 := pow_le_pow_left₀ hy0 hy0d 2
                      -- cF * L* ≥ cF*cL*Ma^2 - cF a^2/2 ≥ cL (cF ε₁² - y0²/2) - cF a²/2
                      have h1 : cF * (cL * Ma^2) ≥ cL * (cF * ε₁^2 - 1/2 * y0^2) := by
                        have g1 := mul_le_mul_of_nonneg_left hFa hcL.le
                        have g2 := mul_nonneg hcL.le hsq
                        linarith only [g1, g2]
                      have h2 : cF * (cL * M^2 - 1/2*x^2) > cF * ((cL - 1/2) * ε₁^2) := by
                        have g1 := mul_le_mul_of_nonneg_left hLa hcF.le
                        have g2 := mul_le_mul_of_nonneg_left hy0sq hcL.le
                        linarith only [g1, g2, h1, key2]
                      exact lt_of_mul_lt_mul_left h2 hcF.le
                    refine ⟨hB, ?_, ?_⟩
                    · by_contra hcon
                      push Not at hcon
                      have hM2 : M^2 ≤ ε₁^2 := pow_le_pow_left₀ m0 m1 2
                      have hcM := mul_le_mul_of_nonneg_left hM2 hcF.le
                      have hs0 : s x = 0 := by
                        have : (s x)^2 ≤ 0 := by linarith only [hcon, hcM]
                        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
                      have hM3 : ε₁^2 ≤ M^2 := by
                        have : cF * ε₁^2 ≤ cF * M^2 := by linarith only [hcon, sq_nonneg (s x)]
                        exact le_of_mul_le_mul_left this hcF
                      have hMe : M = ε₁ := by
                        by_contra hne
                        have := pow_lt_pow_left₀ (lt_of_le_of_ne m1 hne) m0 two_ne_zero
                        linarith only [this, hM3]
                      have hxe : ε₁ ≤ x := by
                        by_contra h; push Not at h
                        have : M = x := by rw [hM, hs0]; simp; exact h.le
                        linarith only [this, hMe, h]
                      have : ε₁^2 ≤ x^2 := pow_le_pow_left₀ hε₁.le hxe 2
                      rw [hMe] at hB
                      linarith only [hB, this]
                    · intro hcF2
                      obtain ⟨h0nn, h0⟩ := hF 0 le_rfl
                      have hy := h0 ε₁ hε₁.le
                      have e1 : (0:ℝ) + ε₁ + α*0*ε₁ = ε₁ := by ring
                      have e2 : (0:ℝ) + s 0 + α*0*s 0 = s 0 := by ring
                      rw [e1, e2, min_self] at hy
                      have hs0 : ε₁ ≤ s 0 := by
                        by_contra h; push Not at h
                        rw [min_eq_left h.le] at hy
                        have hp : 0 < ε₁^2 - (s 0)^2 := by
                          have := pow_lt_pow_left₀ h h0nn two_ne_zero; linarith only [this]
                        have := mul_pos (sub_pos.2 hcF2) hp
                        linarith only [this, hy]
                      have hL0 := hL 0 le_rfl
                      rw [e2, min_eq_right hs0] at hL0
                      have hM2 : M^2 ≤ ε₁^2 := pow_le_pow_left₀ m0 m1 2
                      have hcM : cL * M^2 ≤ cL * ε₁^2 := mul_le_mul_of_nonneg_left hM2 hcL.le
                      have hx2 : x^2 ≤ 0 := by norm_num at hL0; linarith only [hL0, hcM]
                      have hx0 : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hx2 (sq_nonneg x))
                      refine ⟨by linarith, ?_⟩
                      have hMe : M = ε₁ := by rw [hM, hx0, e2, min_eq_right hs0]
                      rw [hMe, hx0]
                      have := pow_le_pow_left₀ hε₁.le hs0 2
                      linarith only [this]

                  have hk1 : 1 < k := by
                    have h2 : (2 * Real.sqrt (2*b))^2 = 8*b := by
                      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
                    have h3 : (2 * Real.sqrt (2*b))^2 < μ^2 := pow_lt_pow_left₀ hμb (by positivity) two_ne_zero
                    rw [hk, lt_div_iff₀ (by positivity)]; linarith
                  have hcm : 0 < (1-η)*k := mul_pos (by linarith) hk0
                  have hcs : 0 < η*k := mul_pos hη0 hk0
                  obtain ⟨BM, CM, DM⟩ := P1 ((1-η)*k) (η*k) (fun a => sM a ()) xM hcm hcs hMF' hMx' hML'
                  obtain ⟨BS, CS, DS⟩ := P1 (η*k) ((1-η)*k) (fun a => sS a ()) xS hcs hcm hSF' hSx' hSL'
                  have hε2 : 0 < ε₁^2 := by positivity
                  rcases lt_or_ge (1/2) (η*k) with h | h
                  · obtain ⟨D1, D2⟩ := DM h
                    constructor
                    · linarith
                    · linarith
                  · have h' : 1/2 < (1-η)*k := by linarith
                    obtain ⟨D1, D2⟩ := DS h'
                    constructor
                    · linarith
                    · linarith
                · intro μ₀ hη h₁ h₂ h₃ h₄ hμ2 hA1 hA2
                  clear h₁ h₂ h₃ h₄ hμ2
                  have h1η : 1 - η = η := by rw [hη]; norm_num
                  rw [h1η] at hSF' hML' ⊢
                  obtain ⟨c, hcdef⟩ : ∃ c, c = η * k := ⟨_, rfl⟩
                  rw [← hcdef] at hSF' hML' hMF' hSL' ⊢
                  have hc : 0 < c := by rw [hcdef, hη]; positivity
                  have h2c : 2 * c = k := by rw [hcdef, hη]; ring
                  have hkK : k * (8*b/μ^2) = 1 := by
                    rw [hk, div_mul_div_comm, mul_comm (μ^2) (8*b), div_self (by positivity)]
                  have hcA : 2*c*(1+α*ε₁)^2 < 1 := by
                    have := mul_lt_mul_of_pos_left hA1 hk0
                    rw [hkK] at this; rw [h2c]; exact this
                  obtain ⟨s0, hs0def⟩ : ∃ s0, s0 = Real.sqrt (1+α*ε₁) := ⟨_, rfl⟩
                  have hs0 : 0 ≤ s0 := by rw [hs0def]; exact Real.sqrt_nonneg _
                  have hαε : 0 ≤ α * ε₁ := mul_nonneg hα hε₁.le
                  have hs0sq : s0^2 = 1 + α*ε₁ := by rw [hs0def]; exact Real.sq_sqrt (by linarith)
                  rw [← hs0def] at hA2
                  have hcs : 1 < 2*c*(s0^2+s0) := by
                    rcases hαε.lt_or_eq with hpos | hzero
                    · have hs1 : 1 < s0 := by
                        by_contra h; push Not at h
                        have : s0^2 ≤ 1^2 := pow_le_pow_left₀ hs0 h 2
                        linarith
                      have eA : α*ε₁ = s0^2 - 1 := by linarith
                      rw [eA] at hA2
                      have hne : (1 + (s0^2 - 1)) - s0 ≠ 0 := by
                        have : 0 < s0 * (s0 - 1) := mul_pos (by linarith) (by linarith)
                        intro h; linarith
                      have eR : (s0^2 - 1) * (1 + (s0^2 - 1)) / ((1 + (s0^2 - 1)) - s0) = s0 * (s0 + 1) := by
                        rw [div_eq_iff hne]; ring
                      rw [eR] at hA2
                      have := mul_lt_mul_of_pos_left hA2 hk0
                      rw [hkK, ← h2c] at this
                      linarith
                    · rw [← hzero] at hA2
                      simp only [zero_mul, zero_div] at hA2
                      have : 0 < 8*b/μ^2 := by positivity
                      linarith
                  clear hA1 hA2 hkK hk hs0def hαε hcdef h1η hη hb hμ hη₀ hη₁ hMx hSx
                  have hU : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → 0 ≤ a + y + α*a*y := by intros; positivity
                  have hc2 : 2*c < 1 := by
                    have h1 : 1 ≤ (1+α*ε₁)^2 := one_le_pow₀ (by linarith [mul_nonneg hα hε₁.le])
                    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2*c)
                    linarith
                  have hD : ∀ a, 0 ≤ a → a ≤ ε₁ → 0 < 1 - 2*c*(1+α*a)^2 := by
                    intro a ha haε
                    have h1 : 1 + α*a ≤ 1 + α*ε₁ := by have := mul_le_mul_of_nonneg_left haε hα; linarith
                    have h2 : (1 + α*a)^2 ≤ (1+α*ε₁)^2 := pow_le_pow_left₀ (by positivity) h1 2
                    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2*c)
                    linarith
                  -- φ a y ≤ Q a y and ≤ c ε₁² - y²/2
                  have hφQ : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 ≤ c * (a + y + α*a*y)^2 := by
                    intro a y ha hy
                    have h0 : 0 ≤ min (a + y + α*a*y) ε₁ := le_min (hU a y ha hy) hε₁.le
                    have h1 := pow_le_pow_left₀ h0 (min_le_left (a + y + α*a*y) ε₁) 2
                    exact mul_le_mul_of_nonneg_left h1 hc.le
                  have hφE : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 ≤ c * ε₁^2 := by
                    intro a y ha hy
                    have h0 : 0 ≤ min (a + y + α*a*y) ε₁ := le_min (hU a y ha hy) hε₁.le
                    have h1 := pow_le_pow_left₀ h0 (min_le_right (a + y + α*a*y) ε₁) 2
                    exact mul_le_mul_of_nonneg_left h1 hc.le
                  have uniq : ∀ a y₁ y₂ : ℝ, 0 ≤ a → a ≤ ε₁ → 0 ≤ y₁ → 0 ≤ y₂ →
                      (∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + y₁ + α*a*y₁) ε₁)^2 - 1/2*y₁^2) →
                      (∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + y₂ + α*a*y₂) ε₁)^2 - 1/2*y₂^2) →
                      y₁ = y₂ := by
                    intro a y₁ y₂ ha haε hy₁ hy₂ H1 H2
                    by_contra hne
                    have hd : 0 < (y₁ - y₂)^2 := by
                      have : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
                      positivity
                    have hm : 0 ≤ (y₁ + y₂)/2 := by positivity
                    have h1 := H1 _ hm
                    have h2 := H2 _ hm
                    have hD' := hD a ha haε
                    have q1 := hφQ a y₁ ha hy₁
                    have q2 := hφQ a y₂ ha hy₂
                    have e1 := hφE a y₁ ha hy₁
                    have e2 := hφE a y₂ ha hy₂
                    rcases le_or_gt (a + (y₁ + y₂)/2 + α*a*((y₁ + y₂)/2)) ε₁ with hle | hgt
                    · rw [min_eq_left hle] at h1 h2
                      have iden : c * (a + (y₁ + y₂)/2 + α*a*((y₁ + y₂)/2))^2 - 1/2*((y₁ + y₂)/2)^2
                          - ((c * (a + y₁ + α*a*y₁)^2 - 1/2*y₁^2) + (c * (a + y₂ + α*a*y₂)^2 - 1/2*y₂^2))/2
                          = (1 - 2*c*(1+α*a)^2) * (y₁ - y₂)^2 / 8 := by ring
                      have : 0 < (1 - 2*c*(1+α*a)^2) * (y₁ - y₂)^2 / 8 := by positivity
                      linarith only [this, iden, h1, h2, q1, q2]
                    · rw [min_eq_right hgt.le] at h1 h2
                      have iden : c * ε₁^2 - 1/2*((y₁ + y₂)/2)^2
                          - ((c * ε₁^2 - 1/2*y₁^2) + (c * ε₁^2 - 1/2*y₂^2))/2
                          = (y₁ - y₂)^2 / 8 := by ring
                      linarith only [iden, h1, h2, e1, e2, hd]
                  have cand_nf : ∀ a, 0 ≤ a → a ≤ ε₁ → a - ε₁ + 2*c*ε₁*(1+α*a)^2 ≤ 0 →
                      ∃ yc, 0 ≤ yc ∧ (∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + yc + α*a*yc) ε₁)^2 - 1/2*yc^2)
                        ∧ (a + yc + α*a*yc) * (1 - 2*c*(1+α*a)^2) = a ∧ a + yc + α*a*yc ≤ ε₁ := by
                    intro a ha haε hq
                    have hD' := hD a ha haε
                    obtain ⟨yc, hyc⟩ : ∃ yc : ℝ, yc = 2*c*(1+α*a)*a/(1 - 2*c*(1+α*a)^2) := ⟨_, rfl⟩
                    have hyc0 : 0 ≤ yc := by rw [hyc]; positivity
                    refine ⟨yc, hyc0, ?_⟩
                    have hDyc : (1 - 2*c*(1+α*a)^2) * yc = 2*c*(1+α*a)*a := by rw [hyc]; exact mul_div_cancel₀ _ hD'.ne'
                    have hUD : (a + yc + α*a*yc) * (1 - 2*c*(1+α*a)^2) = a := by linear_combination (1 + α*a) * hDyc
                    have hUe : a + yc + α*a*yc ≤ ε₁ := by
                      by_contra h; push Not at h
                      have : ε₁ * (1 - 2*c*(1+α*a)^2) < (a + yc + α*a*yc) * (1 - 2*c*(1+α*a)^2) := mul_lt_mul_of_pos_right h hD'
                      linarith only [this, hUD, hq]
                    refine ⟨?_, hUD, hUe⟩
                    intro y hy
                    rw [min_eq_left hUe]
                    have := hφQ a y ha hy
                    have iden : (c * (a + yc + α*a*yc)^2 - 1/2*yc^2) - (c * (a + y + α*a*y)^2 - 1/2*y^2) = (1 - 2*c*(1+α*a)^2)/2 * (y - yc)^2 := by
                      linear_combination (y - yc) * hDyc
                    have : 0 ≤ (1 - 2*c*(1+α*a)^2)/2 * (y - yc)^2 := by positivity
                    linarith only [this, iden, hφQ a y ha hy]
                  have cand_f : ∀ a, 0 ≤ a → a ≤ ε₁ → 0 ≤ a - ε₁ + 2*c*ε₁*(1+α*a)^2 →
                      ∃ t, 0 ≤ t ∧ (∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + t + α*a*t) ε₁)^2 - 1/2*t^2)
                        ∧ a + t + α*a*t = ε₁ := by
                    intro a ha haε hq
                    have hD' := hD a ha haε
                    have hβ : 0 < 1 + α*a := by positivity
                    refine ⟨(ε₁ - a)/(1+α*a), div_nonneg (by linarith) hβ.le, ?_⟩
                    set t := (ε₁ - a)/(1+α*a) with ht
                    have hβt : (1+α*a) * t = ε₁ - a := by rw [ht]; exact mul_div_cancel₀ _ hβ.ne'
                    have hUt : a + t + α*a*t = ε₁ := by linear_combination hβt
                    have ht0 : 0 ≤ t := div_nonneg (by linarith) hβ.le
                    refine ⟨?_, hUt⟩
                    intro y hy
                    rw [hUt, min_self]
                    rcases le_or_gt t y with hty | hty
                    · have h1 := hφE a y ha hy
                      have h2 : t^2 ≤ y^2 := pow_le_pow_left₀ ht0 hty 2
                      linarith only [h1, h2]
                    · have hQ := hφQ a y ha hy
                      -- Q(t) - Q(y) = (t-y)*(2caβ - D(t+y)/2) ≥ 0
                      have iden : (c * ε₁^2 - 1/2*t^2) - (c * (a + y + α*a*y)^2 - 1/2*y^2)
                          = (t - y) * (2*c*a*(1+α*a) - (1 - 2*c*(1+α*a)^2)*(t+y)/2) := by
                        rw [← hUt]; ring
                      have hk : (1+α*a) * (2*c*a*(1+α*a) - (1 - 2*c*(1+α*a)^2)*t) = a - ε₁ + 2*c*ε₁*(1+α*a)^2 := by
                        linear_combination (-(1 - 2*c*(1+α*a)^2)) * hβt
                      have hk2 : 0 ≤ 2*c*a*(1+α*a) - (1 - 2*c*(1+α*a)^2)*t := by
                        by_contra h; push Not at h
                        have := mul_neg_of_pos_of_neg hβ h
                        linarith only [this, hk, hq]
                      have hk3 : 0 ≤ 2*c*a*(1+α*a) - (1 - 2*c*(1+α*a)^2)*(t+y)/2 := by
                        have := mul_pos hD' (sub_pos.2 hty); linarith only [this, hk2]
                      have : 0 ≤ (t - y) * (2*c*a*(1+α*a) - (1 - 2*c*(1+α*a)^2)*(t+y)/2) :=
                        mul_nonneg (by linarith only [hty]) hk3
                      linarith only [this, iden, hQ]
                  have qmono : ∀ a b : ℝ, 0 ≤ a → a < b →
                      a - ε₁ + 2*c*ε₁*(1+α*a)^2 < b - ε₁ + 2*c*ε₁*(1+α*b)^2 := by
                    intro a b ha hab
                    have iden : (b - ε₁ + 2*c*ε₁*(1+α*b)^2) - (a - ε₁ + 2*c*ε₁*(1+α*a)^2)
                        = (b - a) * (1 + 2*c*ε₁*α*(2 + α*(a+b))) := by ring
                    have hb : 0 ≤ b := by linarith only [ha, hab]
                    have : 0 < (b - a) * (1 + 2*c*ε₁*α*(2 + α*(a+b))) := mul_pos (by linarith only [hab]) (by positivity)
                    linarith only [this, iden]
                  have qcont : Continuous (fun a : ℝ => a - ε₁ + 2*c*ε₁*(1+α*a)^2) := by fun_prop
                  have froot : ∀ a, 0 ≤ a → a - ε₁ + 2*c*ε₁*(1+α*a)^2 = 0 → a < 2*c*(1+α*a)*ε₁ := by
                    intro a ha hq
                    by_contra h; push Not at h
                    have hβ : 1 ≤ 1 + α*a := by have := mul_nonneg hα ha; linarith
                    have h1 : 2*c*((1+α*a) + (1+α*a)^2) * ε₁ ≤ 1 * ε₁ := by linarith only [h, hq]
                    have h2 : 2*c*((1+α*a) + (1+α*a)^2) ≤ 1 := le_of_mul_le_mul_right h1 hε₁
                    have h3 : 1 + α*a < s0 := by
                      by_contra h4; push Not at h4
                      have : s0^2 ≤ (1+α*a)^2 := pow_le_pow_left₀ hs0 h4 2
                      have := mul_le_mul_of_nonneg_left (by linarith only [this, h4] : s0^2 + s0 ≤ (1+α*a) + (1+α*a)^2) (by positivity : (0:ℝ) ≤ 2*c)
                      linarith only [this, h2, hcs]
                    have h5 : (1+α*a)^2 < 1 + α*ε₁ := by
                      rw [← hs0sq]; exact pow_lt_pow_left₀ h3 (by linarith only [hβ]) two_ne_zero
                    have h6 : ε₁ ≤ a * (1 + (1+α*a)) := by
                      have := mul_le_mul_of_nonneg_left h (by linarith only [hβ] : (0:ℝ) ≤ 1 + α*a)
                      linarith only [this, hq]
                    have := mul_le_mul_of_nonneg_left h6 hα
                    linarith only [this, h5]
                  have P2 : ∀ (s : ℝ → ℝ) (x : ℝ),
                      (∀ a, 0 ≤ a → 0 ≤ s a ∧ ∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + s a + α*a*s a) ε₁)^2 - 1/2*(s a)^2) →
                      0 ≤ x →
                      (∀ a, 0 ≤ a → c * (min (a + s a + α*a*s a) ε₁)^2 - 1/2*a^2 ≤ c * (min (x + s x + α*x*s x) ε₁)^2 - 1/2*x^2) →
                      x - ε₁ + 2*c*ε₁*(1+α*x)^2 = 0 ∧ x + s x + α*x*s x = ε₁ ∧ x < s x := by
                    intro s x hF hx hL
                    have hsx := (hF x hx).1
                    have hEx := hφE x (s x) hx hsx
                    have hxε : x < ε₁ := by
                      by_contra h; push Not at h
                      have h0 := hL 0 le_rfl
                      have hm0 : 0 ≤ c * (min (0 + s 0 + α*0*s 0) ε₁)^2 := by positivity
                      have hx2' : ε₁^2 ≤ x^2 := pow_le_pow_left₀ hε₁.le h 2
                      have h00 : (1:ℝ)/2 * 0^2 = 0 := by norm_num
                      have hc2' := mul_lt_mul_of_pos_right hc2 (pow_pos hε₁ 2)
                      linarith only [h0, hm0, hEx, hx2', hc2', h00]
                    -- BR at a point equals any candidate
                    have BR : ∀ a, 0 ≤ a → a ≤ ε₁ → ∀ yc, 0 ≤ yc →
                        (∀ y, 0 ≤ y → c * (min (a + y + α*a*y) ε₁)^2 - 1/2*y^2 ≤ c * (min (a + yc + α*a*yc) ε₁)^2 - 1/2*yc^2) →
                        s a = yc := fun a ha haε yc hyc H =>
                      uniq a (s a) yc ha haε (hF a ha).1 hyc (hF a ha).2 H
                    rcases lt_trichotomy (x - ε₁ + 2*c*ε₁*(1+α*x)^2) 0 with hq | hq | hq
                    · exfalso
                      have hqe : 0 < ε₁ - ε₁ + 2*c*ε₁*(1+α*ε₁)^2 := by
                        have : 0 < 2*c*ε₁*(1+α*ε₁)^2 := by positivity
                        linarith only [this]
                      obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, hx₀q⟩ : ∃ x₀ ∈ Set.Icc x ε₁, x₀ - ε₁ + 2*c*ε₁*(1+α*x₀)^2 = 0 :=
                        intermediate_value_Icc hxε.le qcont.continuousOn ⟨hq.le, hqe.le⟩
                      have hxx₀ : x < x₀ := lt_of_le_of_ne hx₀1 (by rintro rfl; linarith only [hq, hx₀q])
                      have hx₀0 : 0 ≤ x₀ := by linarith only [hx, hx₀1]
                      obtain ⟨yc, hyc0, Hc, hUD, hUe⟩ := cand_nf x hx hxε.le hq.le
                      have hsx' := BR x hx hxε.le yc hyc0 Hc
                      obtain ⟨t, ht0, Ht, hUt⟩ := cand_f x₀ hx₀0 hx₀2 hx₀q.ge
                      have hsx₀ := BR x₀ hx₀0 hx₀2 t ht0 Ht
                      have hL₀ := hL x₀ hx₀0
                      rw [hsx₀, hUt, min_self, hsx', min_eq_left hUe] at hL₀
                      have fr := froot x₀ hx₀0 hx₀q
                      have hβ₀ : 1 ≤ 1 + α*x₀ := by have := mul_nonneg hα hx₀0; linarith only [this]
                      -- L0 > 0
                      have hx₀pos' : 0 < x₀ := by linarith only [hx, hxx₀]
                      have hx₀β : x₀ * (1+α*x₀) < ε₁ := by
                        have := mul_lt_mul_of_pos_right fr (by linarith only [hβ₀] : (0:ℝ) < 1 + α*x₀)
                        linarith only [this, hx₀q, hx₀0]
                      have hL0pos : x₀^2 < 2*c*ε₁^2 := by
                        have h1 := mul_lt_mul_of_pos_left fr hx₀pos'
                        have h2 := mul_lt_mul_of_pos_left hx₀β (by positivity : (0:ℝ) < 2*c*ε₁)
                        linarith only [h1, h2]
                      -- x₀ U ≤ x ε₁
                      obtain ⟨U, hUdef⟩ : ∃ U, U = x + yc + α*x*yc := ⟨_, rfl⟩
                      rw [← hUdef] at hUD hL₀ hUe
                      have hDx := hD x hx hxε.le
                      have hDx₀ := hD x₀ hx₀0 hx₀2
                      have hDle : 1 - 2*c*(1+α*x₀)^2 ≤ 1 - 2*c*(1+α*x)^2 := by
                        have : (1+α*x)^2 ≤ (1+α*x₀)^2 :=
                          pow_le_pow_left₀ (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hxx₀.le hα]) 2
                        linarith only [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2*c)]
                      have hU0 : 0 ≤ U := by rw [hUdef]; exact hU x yc hx hyc0
                      have hxU : x₀ * U ≤ x * ε₁ := by
                        have h1 : (1 - 2*c*(1+α*x)^2) * (x₀ * U) = x₀ * x := by linear_combination x₀ * hUD
                        have h2 : x₀ = ε₁ * (1 - 2*c*(1+α*x₀)^2) := by linarith only [hx₀q]
                        have h3 : (1 - 2*c*(1+α*x)^2) * (x₀ * U) ≤ (1 - 2*c*(1+α*x)^2) * (x * ε₁) := by
                          rw [h1]
                          have e : x₀ * x = (x * ε₁) * (1 - 2*c*(1+α*x₀)^2) := by linear_combination x * h2
                          have := mul_le_mul_of_nonneg_left hDle (mul_nonneg hx hε₁.le)
                          linarith only [this, e]
                        exact le_of_mul_le_mul_left h3 hDx
                      have hx2 : x^2 < x₀^2 := pow_lt_pow_left₀ hxx₀ hx two_ne_zero
                      have hxU2 : x₀^2 * U^2 ≤ x^2 * ε₁^2 := by
                        have := pow_le_pow_left₀ (by positivity) hxU 2
                        have e1 : (x₀ * U)^2 = x₀^2 * U^2 := by ring
                        have e2 : (x * ε₁)^2 = x^2 * ε₁^2 := by ring
                        linarith only [this, e1, e2]
                      -- x₀² L* ≤ x² L₀ < x₀² L₀
                      have hA : x₀^2 * (c * U^2 - 1/2*x^2) ≤ x^2 * (c * ε₁^2 - 1/2 * x₀^2) := by
                        have := mul_le_mul_of_nonneg_left hxU2 hc.le
                        linarith only [this]
                      have hB : x^2 * (c * ε₁^2 - 1/2 * x₀^2) < x₀^2 * (c * ε₁^2 - 1/2 * x₀^2) :=
                        mul_lt_mul_of_pos_right hx2 (by linarith only [hL0pos])
                      have hx₀pos : 0 < x₀^2 := by positivity
                      have hC := mul_le_mul_of_nonneg_left hL₀ hx₀pos.le
                      exact lt_irrefl _ (lt_of_le_of_lt (hC.trans hA) hB)
                    · obtain ⟨t, ht0, Ht, hUt⟩ := cand_f x hx hxε.le hq.ge
                      have hsx' := BR x hx hxε.le t ht0 Ht
                      refine ⟨hq, by rw [hsx']; exact hUt, ?_⟩
                      have fr := froot x hx hq
                      have hβ : 0 < 1 + α*x := by positivity
                      have h1 : (1+α*x) * s x = (1+α*x) * (2*c*(1+α*x)*ε₁) := by
                        rw [hsx']; linear_combination hUt - hq
                      have := mul_left_cancel₀ hβ.ne' h1
                      linarith only [this, fr]
                    · exfalso
                      have hq0 : 0 - ε₁ + 2*c*ε₁*(1+α*0)^2 < 0 := by
                        have h := mul_lt_mul_of_pos_right hc2 hε₁
                        simp only [mul_zero, add_zero, one_pow, mul_one]
                        linarith only [h]
                      obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, hx₀q⟩ : ∃ x₀ ∈ Set.Icc 0 x, x₀ - ε₁ + 2*c*ε₁*(1+α*x₀)^2 = 0 :=
                        intermediate_value_Icc hx qcont.continuousOn ⟨hq0.le, hq.le⟩
                      have hxx₀ : x₀ < x := lt_of_le_of_ne hx₀2 (by rintro rfl; linarith only [hq, hx₀q])
                      set x' := (x₀ + x)/2 with hx'
                      have hx'0 : 0 ≤ x' := by positivity
                      have hq' : 0 < x' - ε₁ + 2*c*ε₁*(1+α*x')^2 := by
                        have := qmono x₀ x' hx₀1 (by rw [hx']; linarith only [hxx₀]); linarith only [this, hx₀q]
                      obtain ⟨t, ht0, Ht, hUt⟩ := cand_f x' hx'0 (by rw [hx']; linarith only [hxx₀, hxε]) hq'.le
                      have hsx' := BR x' hx'0 (by rw [hx']; linarith only [hxx₀, hxε]) t ht0 Ht
                      have hL' := hL x' hx'0
                      rw [hsx', hUt, min_self] at hL'
                      have : x'^2 < x^2 := pow_lt_pow_left₀ (by rw [hx']; linarith only [hxx₀]) hx'0 two_ne_zero
                      linarith only [hL', this, hEx]

                  obtain ⟨qM, UM, ltM⟩ := P2 (fun a => sM a ()) xM hMF' hMx' hML'
                  obtain ⟨qS, US, ltS⟩ := P2 (fun a => sS a ()) xS hSF' hSx' hSL'
                  have hxe : xM = xS := by
                    rcases lt_trichotomy xM xS with h | h | h
                    · have := qmono xM xS hMx' h; linarith
                    · exact h
                    · have := qmono xS xM hSx' h; linarith
                  rw [UM, US, min_self]
                  rw [← hxe] at ltS ⊢
                  have h1 := pow_lt_pow_left₀ ltM hMx' two_ne_zero
                  have h2 := pow_lt_pow_left₀ ltS hMx' two_ne_zero
                  constructor
                  · linarith
                  · linarith
