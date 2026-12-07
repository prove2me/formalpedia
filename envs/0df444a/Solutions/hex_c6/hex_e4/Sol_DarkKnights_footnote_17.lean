-- Prove2me | solution 1 for DarkKnights.footnote_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:42:33.05397+00:00
-- url     : https://prove2.me/submissions/48a456f1-8756-4012-a31d-f4dd15e736f1

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma fn17_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma fn17_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma fn17_act_reneg {a d r : ℝ} (hra : r ≤ a) (hrd : r < d) :
    defaultAction a d r = Action.renegotiate := by
  unfold defaultAction
  rw [if_neg, if_pos]
  · exact ⟨hra, by linarith⟩
  · rintro ⟨-, h2⟩; linarith [h2 hra]

lemma fn17_pointLow (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o = (if a < h * b then -(h * b) else 0) ∧
      lenderPayoff a b h o + dealerPayoff a b h o = (if a < h * b then 0 else h * b) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff lenderPayoff at *
  unfold faceValue stake injection at *
  set r := h * b with hr
  have hr0 : 0 ≤ r := mul_nonneg hh hb
  have hr2 : 2 * r ≤ b := by nlinarith
  have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
    ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
  have hopt0 := hopt _ hb0
  by_cases har : a < r
  · rw [if_pos har, if_pos har]
    have hab : a < b := by linarith
    have hstat : equityPayoff a b r = 0 := by
      simp [equityPayoff, fn17_act_liq har hab]
    have hacc0 : accepts a b h (b, 0) := by
      unfold accepts; rw [← hr, hstat]; simp [hstat]
    rw [if_pos hacc0, if_pos hacc0, if_pos hacc0] at hopt0
    simp only at hopt0
    simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, fn17_act_liq har hab] at hopt0
    by_cases hbna : bn ≤ a
    · have hact := fn17_act_rep (r := r) hbna (fun h' => absurd h' (not_le.2 har))
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp only [equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0
      exfalso
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      norm_num at hopt0
      linarith
    · push Not at hbna
      have hact := fn17_act_liq har hbna
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp [equityPayoff, hact]
      rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact]
      norm_num at hopt0 ⊢
      linarith
  · push Not at har
    rw [if_neg (not_lt.2 har), if_neg (not_lt.2 har)]
    by_cases hbr : b ≤ r
    · have hb' : b = 0 := by linarith
      have hbn' : bn = 0 := by linarith
      subst hbn'
      have hr' : r = 0 := by rw [hr, hb', mul_zero]
      have hact : defaultAction a 0 r = Action.repay := fn17_act_rep ha (fun _ => by linarith)
      have hactb : defaultAction a b r = Action.repay :=
        fn17_act_rep (by linarith) (fun _ => by linarith)
      by_cases hacc : accepts a b h (0, θ)
      · have hacc' := hacc
        unfold accepts at hacc'
        rw [← hr] at hacc'
        simp only [equityPayoff, hact, hactb] at hacc'
        simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact]
        rw [hb'] at hacc' ⊢
        have : θ * a = 0 := by nlinarith
        simp only [sub_zero] at this ⊢
        rw [hr']; norm_num; exact mul_eq_zero.1 this
      · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hactb]
        rw [hr']; norm_num; exact hb'
    · push Not at hbr
      have hactb := fn17_act_reneg har hbr
      have hacc0 : accepts a b h (b, 0) := by unfold accepts; simp
      rw [if_pos hacc0, if_pos hacc0, if_pos hacc0] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hactb] at hopt0
      by_cases hacc : accepts a b h (bn, θ)
      · have hacc' := hacc
        unfold accepts at hacc'
        rw [← hr] at hacc'
        simp only [equityPayoff, hactb] at hacc'
        rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
        simp only [if_pos hacc]
        by_cases hbnr : bn ≤ r
        · exfalso
          have hact := fn17_act_rep (hbnr.trans har) (fun _ => hbnr)
          simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0 hacc'
          have : (1 - θ) * (a - bn) = (a - bn) - θ * (a - bn) := by ring
          norm_num at hopt0
          linarith
        · push Not at hbnr
          have hact := fn17_act_reneg har hbnr
          simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact] at hopt0 hacc' ⊢
          have : (1 - θ) * (a - r) = (a - r) - θ * (a - r) := by ring
          norm_num at hopt0 ⊢
          constructor <;> linarith
      · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hactb]
        norm_num

lemma fn17_low (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b h σ) :
    let zR : ℝ := h * b / k ^ α
    premium2 α Z k b h σ = (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < zR}, h * b) ∧
      debtValue2 α Z k b h σ = (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zR ≤ z}, h * b := by
  intro zR
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set T : Set ℝ := {z | z < zR} with hT
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hTm : MeasurableSet T := measurableSet_Iio
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, assetValue α z k < h * b ↔ z < zR := fun z => (lt_div_iff₀ hkα).symm
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(T.indicator (fun _ => h * b) z) ∧
      lenderPayoff (assetValue α z k) b h (σ z)
        = S.indicator (fun _ => h * b) z + T.indicator (fun _ => h * b) z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := fn17_pointLow _ b h ha hb hh hh1 (σ z) (hσ z hz).1 (hσ z hz).2
    by_cases hzt : z < zR
    · have hn : ¬ zR ≤ z := not_le.2 hzt
      rw [if_pos ((hiff z).2 hzt)] at h1 h2
      have hzT : z ∈ T := hzt
      have hzS : z ∉ S := hn
      rw [Set.indicator_of_mem hzT, Set.indicator_of_notMem hzS]
      exact ⟨h1, by linarith⟩
    · have hn : ¬ assetValue α z k < h * b := fun h' => hzt ((hiff z).1 h')
      rw [if_neg hn] at h1 h2
      have hzT : z ∉ T := hzt
      have hzS : z ∈ S := not_lt.1 hzt
      rw [Set.indicator_of_notMem hzT, Set.indicator_of_mem hzS]
      exact ⟨by linarith, by linarith⟩
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -∫ z in Set.Icc (0 : ℝ) Z, T.indicator (fun _ => h * b) z := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hIS : IntegrableOn (S.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hIT : IntegrableOn (T.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hTm
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, S.indicator (fun _ => h * b) z)
        + ∫ z in Set.Icc (0 : ℝ) Z, T.indicator (fun _ => h * b) z := by
    rw [← integral_add hIS hIT]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2)
  have hP : premium2 α Z k b h σ = (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ T, h * b) := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hTm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL, setIntegral_indicator hSm, setIntegral_indicator hTm]
  ring


lemma fn17_not_liq {a d r : ℝ} (hra : r ≤ a) : defaultAction a d r ≠ Action.liquidate := by
  unfold defaultAction
  split_ifs with h1 h2
  · nofun
  · nofun
  · exact absurd ⟨hra, by linarith⟩ h2

lemma fn17_eq_ra {a d r : ℝ} (hra : r ≤ a) (hrd : r ≤ d) : equityPayoff a d r = a - r := by
  rcases eq_or_lt_of_le hrd with h | h
  · subst h
    simp [equityPayoff, fn17_act_rep hra (fun _ => le_refl r)]
  · simp [equityPayoff, fn17_act_reneg hra h]

/-- What each action says about `a`, `d`, `r`. -/
lemma fn17_act_facts (a d r : ℝ) :
    (defaultAction a d r = Action.repay → d ≤ a ∧ (r ≤ a → d ≤ r)) ∧
    (defaultAction a d r = Action.renegotiate → r ≤ a ∧ r < d) ∧
    (defaultAction a d r = Action.liquidate → a < r ∧ a < d) := by
  unfold defaultAction
  split_ifs with h1 h2
  · refine ⟨fun _ => ⟨by linarith [h1.1], fun hr => by linarith [h1.2 hr]⟩, nofun, nofun⟩
  · refine ⟨nofun, fun _ => ⟨h2.1, ?_⟩, nofun⟩
    by_contra hc; push Not at hc
    exact h1 ⟨by linarith [h2.1], fun _ => by linarith⟩
  · refine ⟨nofun, nofun, fun _ => ⟨?_, ?_⟩⟩
    · by_contra hc; push Not at hc; exact h2 ⟨hc, by linarith⟩
    · by_contra hc; push Not at hc
      by_cases hra : r ≤ a
      · exact h2 ⟨hra, by linarith⟩
      · exact h1 ⟨by linarith, fun h' => absurd h' hra⟩

/-- The dealer's payoff from any feasible offer is at most `U`. -/
lemma fn17_upper (a b h : ℝ) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b) :
    dealerPayoff a b h o ≤
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  have hrb : h * b ≤ b := by nlinarith
  have hbr : b - h * b ≤ h * b := by nlinarith
  have hr0 : 0 ≤ h * b := by nlinarith
  have hU : -(h * b) ≤ (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
    split_ifs <;> linarith
  unfold dealerPayoff faceValue stake injection
  by_cases hacc : accepts a b h (bn, θ)
  · have hacc' := hacc
    unfold accepts at hacc'
    have hE0 : equityPayoff a b (h * b) = if a < h * b then 0 else a - h * b := by
      split_ifs with har
      · simp [equityPayoff, fn17_act_liq har (lt_of_lt_of_le har hrb)]
      · exact fn17_eq_ra (not_lt.1 har) hrb
    rw [hE0] at hacc'
    simp only [if_pos hacc]
    simp only at hacc'
    by_cases hbnr : bn ≤ h * b
    · by_cases hbna : bn ≤ a
      · have hact := fn17_act_rep (r := h * b) hbna (fun _ => hbnr)
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        by_cases har : a < h * b
        · have : θ * (a - bn) ≤ a - bn := by nlinarith
          split_ifs <;> linarith
        · push Not at har
          rw [if_neg (not_lt.2 har)] at hacc'
          have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
            rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hU0]
          nlinarith
      · push Not at hbna
        have hact := fn17_act_liq (lt_of_lt_of_le hbna hbnr) hbna
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
    · push Not at hbnr
      by_cases har : a < h * b
      · have hact := fn17_act_liq har (lt_trans har hbnr)
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
      · push Not at har
        have hact := fn17_act_reneg har hbnr
        rw [if_neg (not_lt.2 har)] at hacc'
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
          rw [if_neg (by linarith), if_neg (by linarith)]
        rw [hU0]
        nlinarith
  · simp only [if_neg hacc]
    by_cases har : a < h * b
    · simp only [liqInd, equityPayoff, fn17_act_liq har (lt_of_lt_of_le har hrb), ↓reduceIte]
      linarith
    · push Not at har
      have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hU0]
      simp only [liqInd, if_neg (fn17_not_liq har)]
      simp

/-- Some feasible offer gives the dealer `U`. -/
lemma fn17_lower (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1) :
    ∃ o ∈ offerSet b, dealerPayoff a b h o =
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
  have hrb : h * b ≤ b := by nlinarith
  by_cases h1 : a < b - h * b
  · have har : a < h * b := by nlinarith
    have hliq := fn17_act_liq har (by linarith : a < b)
    have hacc : accepts a b h (b, 0) := by unfold accepts; simp
    refine ⟨(b, 0), ⟨⟨hb, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩, ?_⟩
    rw [if_pos h1]
    simp [dealerPayoff, faceValue, stake, injection, hacc, equityPayoff, liqInd, hliq]
  by_cases h2 : a < h * b
  · have hliq := fn17_act_liq h2 (lt_of_lt_of_le h2 hrb)
    have hrep := fn17_act_rep (r := h * b) (le_refl a) (fun h' => absurd h' (not_le.2 h2))
    have hacc : accepts a b h (a, 1) := by
      unfold accepts; simp [equityPayoff, hliq]
    refine ⟨(a, 1), ⟨⟨ha, by linarith⟩, ⟨zero_le_one, le_refl _⟩⟩, ?_⟩
    rw [if_neg h1, if_pos h2]
    simp [dealerPayoff, faceValue, stake, injection, hacc, equityPayoff, liqInd, hrep]
  · push Not at h2
    have hacc : accepts a b h (b, 0) := by unfold accepts; simp
    refine ⟨(b, 0), ⟨⟨hb, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩, ?_⟩
    rw [if_neg h1, if_neg (not_lt.2 h2)]
    simp [dealerPayoff, faceValue, stake, injection, hacc, liqInd, fn17_not_liq h2]

/-- Pointwise payoffs at a dealer-optimal offer: the dealer gets `U`, and away from
`a = b − h b` the lender and dealer together get `0`, `a` or `h b` by region. -/
lemma fn17_pointMid (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o =
        (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) ∧
      (a ≠ b - h * b → lenderPayoff a b h o + dealerPayoff a b h o =
        (if a < b - h * b then 0 else if a < h * b then a else h * b)) := by
  have hD : dealerPayoff a b h o =
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
    obtain ⟨o', ho', he⟩ := fn17_lower a b h ha hb hh hh1
    exact le_antisymm (fn17_upper a b h hb hh hh1 o ho) (he ▸ hopt o' ho')
  refine ⟨hD, fun hne => ?_⟩
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  set r := h * b with hr
  have hrb : r ≤ b := by nlinarith
  have hbr : b - r ≤ r := by nlinarith
  have hr0 : 0 ≤ r := by nlinarith
  have hE0 : equityPayoff a b r = if a < r then 0 else a - r := by
    split_ifs with har
    · simp [equityPayoff, fn17_act_liq har (lt_of_lt_of_le har hrb)]
    · exact fn17_eq_ra (not_lt.1 har) hrb
  -- unify accepted and rejected offers: face value `d`, stake `t`, injection `b − d`
  obtain ⟨d, t, hd0, hdb, ht0, ht1, hacc, hDd, hS⟩ : ∃ d t : ℝ, 0 ≤ d ∧ d ≤ b ∧ 0 ≤ t ∧ t ≤ 1 ∧
      equityPayoff a b r ≤ (1 - t) * equityPayoff a d r ∧
      dealerPayoff a b h (bn, θ) = t * equityPayoff a d r - (b - d) - r * liqInd a d r ∧
      lenderPayoff a b h (bn, θ) + dealerPayoff a b h (bn, θ)
        = t * equityPayoff a d r + debtPayoff a d r := by
    unfold dealerPayoff lenderPayoff faceValue stake injection
    by_cases hA : accepts a b h (bn, θ)
    · refine ⟨bn, θ, hbn0, hbnb, hθ0, hθ1, hA, ?_, ?_⟩
      · simp only [if_pos hA, ← hr]
      · simp only [if_pos hA, ← hr]; ring
    · refine ⟨b, 0, hb, le_refl _, le_refl _, zero_le_one, by simp, ?_, ?_⟩
      · simp only [if_neg hA, ← hr]; ring
      · simp only [if_neg hA, ← hr]; ring
  rw [hS]
  rw [hDd] at hD
  rw [hE0] at hacc
  obtain ⟨fRep, fRen, fLiq⟩ := fn17_act_facts a d r
  rcases hact : defaultAction a d r
  · obtain ⟨hda, hdr⟩ := fRep hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hD hacc ⊢
    by_cases h1 : a < b - r
    · exfalso
      rw [if_pos h1] at hD
      have : t * (a - d) ≤ a - d := by nlinarith
      linarith
    by_cases h2 : a < r
    · rw [if_neg h1, if_pos h2] at hD ⊢
      linarith
    · push Not at h2
      rw [if_neg h1, if_neg (not_lt.2 h2)] at hD ⊢
      rw [if_neg (not_lt.2 h2)] at hacc
      have := hdr h2
      nlinarith
  · obtain ⟨hra, hrd⟩ := fRen hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hD hacc ⊢
    rw [if_neg (by linarith), if_neg (not_lt.2 hra)] at hD ⊢
    rw [if_neg (not_lt.2 hra)] at hacc
    nlinarith
  · obtain ⟨har, had⟩ := fLiq hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, ↓reduceIte] at hD hacc ⊢
    by_cases h1 : a < b - r
    · rw [if_pos h1]; ring
    · exfalso
      rw [if_neg h1, if_pos har] at hD
      have : b - r < a := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)
      linarith

lemma fn17_mid (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b h σ) :
    let zL : ℝ := (b - h * b) / k ^ α
    let zR : ℝ := h * b / k ^ α
    premium2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < zL}, h * b)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zL ≤ z ∧ z < zR}, (b - z * k ^ α)) ∧
      debtValue2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zL ≤ z ∧ z < zR}, z * k ^ α)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zR ≤ z}, h * b) := by
  intro zL zR
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set A : Set ℝ := {z | z < zL} with hAdef
  set B : Set ℝ := {z | zL ≤ z ∧ z < zR} with hBdef
  set C : Set ℝ := {z | zR ≤ z} with hCdef
  have hAm : MeasurableSet A := measurableSet_lt measurable_id measurable_const
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have hCm : MeasurableSet C := measurableSet_le measurable_const measurable_id
  have hiL : ∀ z : ℝ, assetValue α z k < b - h * b ↔ z < zL := fun z => (lt_div_iff₀ hkα).symm
  have hiR : ∀ z : ℝ, assetValue α z k < h * b ↔ z < zR := fun z => (lt_div_iff₀ hkα).symm
  let fA : ℝ → ℝ := A.indicator (fun _ => h * b)
  let fB : ℝ → ℝ := B.indicator (fun z => b - z * k ^ α)
  let gB : ℝ → ℝ := B.indicator (fun z => z * k ^ α)
  let gC : ℝ → ℝ := C.indicator (fun _ => h * b)
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(fA z + fB z) ∧
      (z ≠ zL → lenderPayoff (assetValue α z k) b h (σ z) = gB z + gC z + fA z + fB z) := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := fn17_pointMid _ b h ha hb hh hh1 (σ z) (hσ z hz).1 (hσ z hz).2
    have hne : z ≠ zL → assetValue α z k ≠ b - h * b := fun hz' he => by
      apply hz'
      simp only [zL, ← he, assetValue]
      field_simp
    simp only [fA, fB, gB, gC]
    by_cases hzA : z < zL
    · have hzR : z < zR := by
        have := (hiL z).2 hzA
        exact (hiR z).1 (by nlinarith)
      have mA : z ∈ A := hzA
      have mB : z ∉ B := fun hm => absurd hm.1 (not_le.2 hzA)
      have mC : z ∉ C := fun hm => absurd hm (not_le.2 hzR)
      rw [if_pos ((hiL z).2 hzA)] at h1 h2
      rw [Set.indicator_of_mem mA, Set.indicator_of_notMem mB, Set.indicator_of_notMem mB,
        Set.indicator_of_notMem mC]
      refine ⟨by rw [h1]; ring, fun hz' => ?_⟩
      have := h2 (hne hz')
      linarith
    · push Not at hzA
      have mA : z ∉ A := fun hm => absurd hm (not_lt.2 hzA)
      rw [if_neg (by rw [hiL]; exact not_lt.2 hzA)] at h1 h2
      rw [Set.indicator_of_notMem mA]
      by_cases hzR : z < zR
      · have mB : z ∈ B := ⟨hzA, hzR⟩
        have mC : z ∉ C := fun hm => absurd hm (not_le.2 hzR)
        rw [if_pos ((hiR z).2 hzR)] at h1 h2
        rw [Set.indicator_of_mem mB, Set.indicator_of_mem mB, Set.indicator_of_notMem mC]
        refine ⟨by rw [h1]; simp [assetValue], fun hz' => ?_⟩
        have := h2 (hne hz')
        simp only [assetValue] at this h1 ⊢
        linarith
      · have mB : z ∉ B := fun hm => hzR hm.2
        have mC : z ∈ C := not_lt.1 hzR
        rw [if_neg (by rw [hiR]; exact hzR)] at h1 h2
        rw [Set.indicator_of_notMem mB, Set.indicator_of_notMem mB, Set.indicator_of_mem mC]
        refine ⟨by rw [h1]; ring, fun hz' => ?_⟩
        have := h2 (hne hz')
        linarith
  have hIA : IntegrableOn fA (Set.Icc 0 Z) := (continuous_const.integrableOn_Icc).indicator hAm
  have hIB : IntegrableOn fB (Set.Icc 0 Z) :=
    ((by fun_prop : Continuous fun z : ℝ => b - z * k ^ α).integrableOn_Icc).indicator hBm
  have hIgB : IntegrableOn gB (Set.Icc 0 Z) :=
    ((by fun_prop : Continuous fun z : ℝ => z * k ^ α).integrableOn_Icc).indicator hBm
  have hIgC : IntegrableOn gC (Set.Icc 0 Z) := (continuous_const.integrableOn_Icc).indicator hCm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -((∫ z in Set.Icc (0 : ℝ) Z, fA z) + ∫ z in Set.Icc (0 : ℝ) Z, fB z) := by
    rw [← integral_add hIA hIB, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, gB z) + (∫ z in Set.Icc (0 : ℝ) Z, gC z)
        + (∫ z in Set.Icc (0 : ℝ) Z, fA z) + ∫ z in Set.Icc (0 : ℝ) Z, fB z := by
    have h1 : IntegrableOn (fun z => gB z + gC z) (Set.Icc 0 Z) := hIgB.add hIgC
    have h2 : IntegrableOn (fun z => gB z + gC z + fA z) (Set.Icc 0 Z) := h1.add hIA
    rw [← integral_add hIgB hIgC, ← integral_add h1 hIA, ← integral_add h2 hIB]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [(Set.countable_singleton zL).ae_notMem volume] with z hz hzI
    exact (hpt z hzI).2 hz
  have hP : premium2 α Z k b h σ =
      (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ A, h * b)
        + ∫ z in Set.Icc (0 : ℝ) Z ∩ B, (b - z * k ^ α)) := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hAm, ← setIntegral_indicator hBm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL]
  simp only [fA, fB, gB, gC]
  rw [setIntegral_indicator hAm, setIntegral_indicator hBm, setIntegral_indicator hBm,
    setIntegral_indicator hCm]
  ring


lemma fn17_pointHigh (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 ≤ h)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o = (if a < b then a - b else 0) ∧ lenderPayoff a b h o = b := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff lenderPayoff at *
  unfold faceValue stake injection at *
  set r := h * b with hr
  have hbr : b ≤ r := by nlinarith
  by_cases hab : a < b
  · rw [if_pos hab]
    have hstat : equityPayoff a b r = 0 := by
      simp [equityPayoff, fn17_act_liq (by linarith : a < r) hab]
    have hacc1 : ((a, 1) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨ha, hab.le⟩, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
    have hopt1 := hopt _ hacc1
    have hacta : defaultAction a a r = Action.repay :=
      fn17_act_rep (le_refl a) (fun _ => by linarith)
    have hA1 : accepts a b h (a, 1) := by
      unfold accepts; rw [← hr, hstat]; simp
    rw [if_pos hA1, if_pos hA1, if_pos hA1] at hopt1
    simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hacta] at hopt1
    by_cases hbna : bn ≤ a
    · have hact := fn17_act_rep (r := r) hbna (fun _ => by linarith)
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp only [equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hact] at hopt1 ⊢
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      norm_num at hopt1 ⊢
      linarith
    · push Not at hbna
      have hact := fn17_act_liq (by linarith : a < r) hbna
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp [equityPayoff, hact]
      simp only [if_pos hacc, equityPayoff, liqInd, ↓reduceIte, debtPayoff,
        hact] at hopt1 ⊢
      norm_num at hopt1 ⊢
      constructor <;> linarith
  · rw [if_neg hab]
    push Not at hab
    have hactb : defaultAction a b r = Action.repay := fn17_act_rep hab (fun _ => hbr)
    by_cases hacc : accepts a b h (bn, θ)
    · have hacc' := hacc
      unfold accepts at hacc'
      rw [← hr] at hacc'
      have hact := fn17_act_rep (r := r) (hbnb.trans hab) (fun _ => hbnb.trans hbr)
      simp only [equityPayoff, hact, hactb] at hacc'
      have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
        ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
      have hopt0 := hopt _ hb0
      have hB0 : accepts a b h (b, 0) := by unfold accepts; simp
      rw [if_pos hB0, if_pos hB0, if_pos hB0] at hopt0
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hact, hactb] at hopt0 ⊢
      have : (1 - θ) * (a - bn) = (a - bn) - θ * (a - bn) := by ring
      norm_num at hopt0 ⊢
      linarith
    · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hactb]
      norm_num

lemma fn17_values (α Z k b h : ℝ) (hk : 0 < k) (hb : 0 ≤ b) (hh : 1 ≤ h)
    (σ : ℝ → ℝ × ℝ) (hσ : IsDealerOptimal α Z k b h σ) :
    premium2 α Z k b h σ =
        (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, (b - z * k ^ α) ∧
      debtValue2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, z * k ^ α)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, b) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set T : Set ℝ := {z | z < b / k ^ α} with hT
  set S : Set ℝ := {z | b / k ^ α ≤ z} with hS
  have hTm : MeasurableSet T := measurableSet_Iio
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, assetValue α z k < b ↔ z < b / k ^ α := fun z => (lt_div_iff₀ hkα).symm
  set g : ℝ → ℝ := fun z => b - z * k ^ α with hg
  set f : ℝ → ℝ := fun z => z * k ^ α with hf
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(T.indicator g z) ∧
      lenderPayoff (assetValue α z k) b h (σ z)
        = T.indicator f z + S.indicator (fun _ => b) z + T.indicator g z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := fn17_pointHigh _ b h ha hb hh (σ z) (hσ z hz).1 (hσ z hz).2
    by_cases hzt : z < b / k ^ α
    · have hzT : z ∈ T := hzt
      have hzS : z ∉ S := not_le.2 hzt
      rw [if_pos ((hiff z).2 hzt)] at h1
      rw [Set.indicator_of_mem hzT, Set.indicator_of_mem hzT, Set.indicator_of_notMem hzS, h1, h2]
      simp only [hg, hf, assetValue]
      constructor <;> ring
    · have hn : ¬ assetValue α z k < b := fun h' => hzt ((hiff z).1 h')
      rw [if_neg hn] at h1
      have hzT : z ∉ T := hzt
      have hzS : z ∈ S := not_lt.1 hzt
      rw [Set.indicator_of_notMem hzT, Set.indicator_of_notMem hzT, Set.indicator_of_mem hzS,
        h1, h2]
      simp
  have hcg : Continuous g := by fun_prop
  have hcf : Continuous f := by fun_prop
  have hIg : IntegrableOn (T.indicator g) (Set.Icc 0 Z) := (hcg.integrableOn_Icc).indicator hTm
  have hIf : IntegrableOn (T.indicator f) (Set.Icc 0 Z) := (hcf.integrableOn_Icc).indicator hTm
  have hIS : IntegrableOn (S.indicator (fun _ : ℝ => b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -∫ z in Set.Icc (0 : ℝ) Z, T.indicator g z := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, T.indicator f z)
        + (∫ z in Set.Icc (0 : ℝ) Z, S.indicator (fun _ => b) z)
        + ∫ z in Set.Icc (0 : ℝ) Z, T.indicator g z := by
    have hIfS : IntegrableOn (fun z => T.indicator f z + S.indicator (fun _ => b) z)
        (Set.Icc 0 Z) := hIf.add hIS
    rw [← integral_add hIf hIS, ← integral_add hIfS hIg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2)
  have hP : premium2 α Z k b h σ = (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ T, g z := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hTm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL, setIntegral_indicator hTm, setIntegral_indicator hSm, setIntegral_indicator hTm]
  ring


lemma fn17_const (Z c t : ℝ) (ht0 : 0 ≤ t) (htZ : t ≤ Z) :
    ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | t ≤ z}, c = c * (Z - t) := by
  have hset : Set.Icc (0 : ℝ) Z ∩ {z | t ≤ z} = Set.Icc t Z := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  rw [hset, setIntegral_const, Real.volume_real_Icc_of_le htZ, smul_eq_mul]
  ring

lemma fn17_lin (Z D s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htZ : t ≤ Z) :
    ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | s ≤ z ∧ z < t}, z * D = D * (t ^ 2 - s ^ 2) / 2 := by
  have hset : Set.Icc (0 : ℝ) Z ∩ {z | s ≤ z ∧ z < t} = Set.Ico s t := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_setOf_eq]
    constructor
    · rintro ⟨-, h3⟩; exact h3
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h2⟩
  rw [hset, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hst, intervalIntegral.integral_mul_const, integral_id]
  ring

lemma fn17_closed (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hbZ : b ≤ Z * k ^ α) (hh : 0 ≤ h) (hh1 : h ≤ 1) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b h σ) :
    debtValue2 α Z k b h σ =
      h * b - b ^ 2 / (Z * k ^ α) * (if h ≤ 1 / 2 then h ^ 2 else h ^ 2 - h + 1 / 2) := by
  have hD : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hB : b / k ^ α ≤ Z := by rw [div_le_iff₀ hD]; linarith
  have hR0 : 0 ≤ h * b / k ^ α := by positivity
  have hRZ : h * b / k ^ α ≤ Z := by
    refine le_trans ?_ hB
    exact div_le_div_of_nonneg_right (by nlinarith) hD.le
  split_ifs with hh2
  · rw [(fn17_low α Z k b h hα hα1 hZ hk hb hh hh2 σ hσ).2, fn17_const Z _ _ hR0 hRZ]
    field_simp
  · push Not at hh2
    rw [(fn17_mid α Z k b h hα hα1 hZ hk hb hh2 hh1 σ hσ).2, fn17_const Z _ _ hR0 hRZ,
      fn17_lin Z _ _ _ (by apply div_nonneg <;> nlinarith)
        (div_le_div_of_nonneg_right (by nlinarith) hD.le) hRZ]
    field_simp
    ring

theorem solution (α Z k b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hbZ : b ≤ Z * k ^ α) (σ : ℝ → ℝ → ℝ × ℝ)
    (hσ : ∀ h : ℝ, 0 ≤ h → IsDealerOptimal α Z k b h (σ h)) :
    (0 < b → StrictMonoOn (fun h => debtValue2 α Z k b h (σ h)) (Set.Icc (0 : ℝ) 1)) ∧
      ∀ h : ℝ, 0 ≤ h → debtValue2 α Z k b h (σ h) ≤ debtValue2 α Z k b 1 (σ 1) := by
  have hD : 0 < Z * k ^ α := mul_pos hZ (Real.rpow_pos_of_pos hk α)
  set c := b ^ 2 / (Z * k ^ α) with hc
  have hc0 : 0 ≤ c := by positivity
  -- c ≤ b, and c < b unless b = 0 or b = Z k^α
  have hcb : c ≤ b := by
    rw [hc, div_le_iff₀ hD]; nlinarith
  have hM : ∀ h ∈ Set.Icc (0 : ℝ) 1, debtValue2 α Z k b h (σ h) =
      h * b - c * (if h ≤ 1 / 2 then h ^ 2 else h ^ 2 - h + 1 / 2) := fun h hh =>
    fn17_closed α Z k b h hα hα1 hZ hk hb hbZ hh.1 hh.2 (σ h) (hσ h hh.1)
  have hmono : ∀ h₁ ∈ Set.Icc (0 : ℝ) 1, ∀ h₂ ∈ Set.Icc (0 : ℝ) 1, h₁ < h₂ →
      0 < b → debtValue2 α Z k b h₁ (σ h₁) < debtValue2 α Z k b h₂ (σ h₂) := by
    intro h₁ hh₁ h₂ hh₂ hlt hb0
    have hcp : 0 < c := by positivity
    rw [hM h₁ hh₁, hM h₂ hh₂]
    obtain ⟨h10, h11⟩ := hh₁
    obtain ⟨h20, h21⟩ := hh₂
    split_ifs with e1 e2 e2
    · nlinarith [mul_pos hcp (sub_pos.2 hlt)]
    · have hX : 0 < (h₂ - 1 / 2) * (3 / 2 - h₂) := mul_pos (by linarith) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 hlt.le) (sub_nonneg.2 hcb), mul_pos hcp hX,
        mul_nonneg hc0 (sq_nonneg (h₁ - 1 / 2))]
    · nlinarith [mul_pos hcp (sub_pos.2 hlt)]
    · nlinarith [mul_pos hcp (sub_pos.2 hlt)]
  refine ⟨fun hb0 h₁ hh₁ h₂ hh₂ hlt => hmono h₁ hh₁ h₂ hh₂ hlt hb0, fun h hh => ?_⟩
  rcases le_or_gt h 1 with h1 | h1
  · rcases hb.lt_or_eq with hb0 | hb0
    · rcases h1.lt_or_eq with h1' | h1'
      · exact (hmono h ⟨hh, h1⟩ 1 ⟨zero_le_one, le_rfl⟩ h1' hb0).le
      · rw [h1']
    · rw [hM h ⟨hh, h1⟩, hM 1 ⟨zero_le_one, le_rfl⟩, hc, ← hb0]
      simp
  · rw [(fn17_values α Z k b h hk hb h1.le (σ h) (hσ h hh)).2,
      (fn17_values α Z k b 1 hk hb le_rfl (σ 1) (hσ 1 zero_le_one)).2]
