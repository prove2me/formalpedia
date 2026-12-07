-- Prove2me | solution 1 for DarkKnights.eq_16_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:39:29.54136+00:00
-- url     : https://prove2.me/submissions/9a842dd7-5a3b-4dfd-9d46-9ebf8dcf234e

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma dk1617_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma dk1617_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma dk1617_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b 1 o' ≤ dealerPayoff a b 1 o) :
    dealerPayoff a b 1 o = (a - b) - (if b ≤ a then a - b else 0) ∧
      lenderPayoff a b 1 o = b ∧ ownerPayoff a b 1 o = (if b ≤ a then a - b else 0) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff at hopt
  unfold dealerPayoff lenderPayoff ownerPayoff
  unfold faceValue stake injection at *
  by_cases hba : b ≤ a
  · simp only [if_pos hba]
    have hactb : defaultAction a b b = Action.repay := dk1617_act_rep hba (fun _ => le_refl b)
    have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
    have hopt0 := hopt _ hb0
    have hacc0 : accepts a b 1 (b, 0) := by unfold accepts; simp
    have hact : defaultAction a bn b = Action.repay :=
      dk1617_act_rep (hbnb.trans hba) (fun _ => hbnb)
    by_cases hacc : accepts a b 1 (bn, θ)
    · have hacc' := hacc
      unfold accepts at hacc'
      simp only [one_mul, equityPayoff, hact, hactb] at hacc'
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hactb, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · simp only [if_pos hacc0, if_neg hacc, one_mul, equityPayoff, liqInd, debtPayoff, hactb,
        reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      norm_num
  · push Not at hba
    simp only [if_neg (not_le.2 hba)]
    have hactb : defaultAction a b b = Action.liquidate := dk1617_act_liq hba hba
    have hstat : equityPayoff a b b = 0 := by simp [equityPayoff, hactb]
    have haa : ((a, 1) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨ha, hba.le⟩, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
    have hopt0 := hopt _ haa
    have hacta : defaultAction a a b = Action.repay :=
      dk1617_act_rep (le_refl a) (fun h' => absurd h' (not_le.2 hba))
    have hacc0 : accepts a b 1 (a, 1) := by
      unfold accepts; simp only [one_mul, hstat]; simp
    by_cases hbna : bn ≤ a
    · have hact : defaultAction a bn b = Action.repay :=
        dk1617_act_rep hbna (fun h' => absurd h' (not_le.2 hba))
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · push Not at hbna
      have hact : defaultAction a bn b = Action.liquidate := dk1617_act_liq hba hbna
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]; simp
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Eq. (15) for every `k ≥ 0`, with `(a − b)⁺` written as `max (a − b) 0`. -/
lemma dk1617_value (α Z τ k b : ℝ) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (σ : ℝ → ℝ × ℝ) (hσ : IsDealerOptimal α Z k b 1 σ) :
    firmValue2 α Z τ k b 1 σ =
      -k + (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α)
        - τ * ((1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z, max (z * k ^ α - b) 0) := by
  have hkα : 0 ≤ k ^ α := Real.rpow_nonneg hk α
  set g : ℝ → ℝ := fun z => max (z * k ^ α - b) 0 with hg
  have hm : ∀ a : ℝ, (if b ≤ a then a - b else 0) = max (a - b) 0 := by
    intro a
    split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b 1 (σ z) = (z * k ^ α - b) - g z ∧
      lenderPayoff (assetValue α z k) b 1 (σ z) = b ∧
      ownerPayoff (assetValue α z k) b 1 (σ z) = g z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα
    obtain ⟨h1, h2, h3⟩ := dk1617_point _ b ha hb (σ z) (hσ z hz).1 (hσ z hz).2
    rw [hm] at h1 h3
    exact ⟨h1, h2, h3⟩
  have hIg : IntegrableOn g (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIb : IntegrableOn (fun _ : ℝ => b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hIa : IntegrableOn (fun z : ℝ => z * k ^ α) (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIab : IntegrableOn (fun z : ℝ => z * k ^ α - b) (Set.Icc 0 Z) := hIa.sub hIb
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b 1 (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α) - (∫ z in Set.Icc (0 : ℝ) Z, b)
        - ∫ z in Set.Icc (0 : ℝ) Z, g z := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1),
      integral_sub hIab hIg, integral_sub hIa hIb]
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, b :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.1)
  have hO : ∫ z in Set.Icc (0 : ℝ) Z, ownerPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, g z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.2)
  unfold firmValue2 debtValue2 premium2 expect
  rw [hD, hL, hO]
  ring

lemma dk1617_int (α Z k : ℝ) (hZ : 0 < Z) :
    ∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α = Z ^ 2 / 2 * k ^ α := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hZ.le,
    intervalIntegral.integral_mul_const, integral_id]
  ring

/-- `−k + (Z/2) k^α ≤ −k* + (Z/2) k*^α` for `k* = (αZ/2)^{1/(1−α)}`. -/
lemma dk1617_kstar (α Z : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (k : ℝ) (hk : 0 ≤ k) :
    -k + Z / 2 * k ^ α
      ≤ -(α * Z / 2) ^ (1 / (1 - α)) + Z / 2 * ((α * Z / 2) ^ (1 / (1 - α))) ^ α := by
  set kstar := (α * Z / 2) ^ (1 / (1 - α)) with hkstar
  set c := Z / 2 with hc
  have hks0 : 0 < kstar := by rw [hkstar]; positivity
  have hks : kstar ^ (1 - α) = α * c := by
    rw [hkstar, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
      Real.rpow_one, hc]
    ring
  have hsplit : kstar = kstar ^ α * kstar ^ (1 - α) := by
    rw [← Real.rpow_add hks0]; simp
  have amgm := Real.geom_mean_le_arith_mean2_weighted hα.le (by linarith : 0 ≤ 1 - α) hk
    hks0.le (by ring)
  rw [hks] at amgm hsplit
  have : α * (-k + c * k ^ α) ≤ α * (-kstar + c * kstar ^ α) := by nlinarith
  exact le_of_mul_le_mul_left this hα

theorem solution (α Z τ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (σ : ℝ → ℝ → ℝ → ℝ × ℝ)
    (hσ : ∀ k b : ℝ, 0 ≤ k → 0 ≤ b → DarkKnights.IsDealerOptimal α Z k b 1 (σ k b)) :
    let kstar : ℝ := (α * Z / 2) ^ (1 / (1 - α))
    (∀ k : ℝ, 0 ≤ k → ∀ b : ℝ, 0 ≤ b →
        DarkKnights.firmValue2 α Z τ k b 1 (σ k b)
          ≤ DarkKnights.firmValue2 α Z τ k (Z * k ^ α) 1 (σ k (Z * k ^ α))) ∧
      (∀ k : ℝ, 0 ≤ k →
        DarkKnights.firmValue2 α Z τ k (Z * k ^ α) 1 (σ k (Z * k ^ α))
          ≤ DarkKnights.firmValue2 α Z τ kstar (Z * kstar ^ α) 1
              (σ kstar (Z * kstar ^ α))) ∧
      (∀ k : ℝ, 0 ≤ k →
        (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α) - k
          ≤ (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z, z * kstar ^ α) - kstar) := by
  intro kstar
  have hks0 : 0 ≤ kstar := by simp only [kstar]; positivity
  have hbs0 : ∀ k, 0 ≤ k → 0 ≤ Z * k ^ α := fun k hk =>
    mul_nonneg hZ.le (Real.rpow_nonneg hk α)
  have hmean : ∀ k, (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α) = Z / 2 * k ^ α := by
    intro k; rw [dk1617_int α Z k hZ]; field_simp
  -- at `b = Z k^α` the penalty integrand vanishes on `[0, Z]`
  have hV : ∀ k, 0 ≤ k →
      firmValue2 α Z τ k (Z * k ^ α) 1 (σ k (Z * k ^ α)) = -k + Z / 2 * k ^ α := by
    intro k hk
    rw [dk1617_value α Z τ k _ hk (hbs0 k hk) _ (hσ k _ hk (hbs0 k hk)), hmean,
      setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) (fun z hz => by
        have := Real.rpow_nonneg hk α
        exact max_eq_right (by nlinarith [hz.2]))]
    simp
  refine ⟨fun k hk b hb => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hV k hk, dk1617_value α Z τ k b hk hb _ (hσ k b hk hb), hmean]
    have : 0 ≤ ∫ z in Set.Icc (0 : ℝ) Z, max (z * k ^ α - b) 0 :=
      setIntegral_nonneg measurableSet_Icc (fun z _ => le_max_right _ _)
    have : 0 ≤ τ * ((1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z, max (z * k ^ α - b) 0) :=
      mul_nonneg hτ0 (mul_nonneg (by positivity) this)
    linarith
  · rw [hV k hk, hV kstar hks0]
    exact dk1617_kstar α Z hα hα1 hZ k hk
  · rw [hmean, hmean]
    linarith [dk1617_kstar α Z hα hα1 hZ k hk]
