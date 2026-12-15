-- Prove2me | solution 1 for StructBandit.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:08:15.141966+00:00
-- url     : https://prove2.me/submissions/b129a577-e8cd-4034-b4d3-af17b6586b9b

import Mathlib
import Definitions.hex_a6.hex_b3.Def_StructBandit_dusaPolicy

open scoped BigOperators
open StructBandit

namespace SB11

variable {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ}

lemma real_key (c a b w : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : c * a ≤ b) (hw : 0 < w) :
    c * (a * Real.log (w / a)) ≤ b * Real.log ((c * w + (b - c * a)) / b) := by
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hc ha) hb
  have hcv : (c * a / b) • Real.log (w / a) + ((b - c * a) / b) • Real.log 1 ≤
      Real.log ((c * a / b) • (w / a) + ((b - c * a) / b) • (1 : ℝ)) :=
    strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.2 (div_pos hw ha)) (Set.mem_Ioi.2 one_pos) (by positivity)
      (div_nonneg (by linarith) hb0.le) (by field_simp; ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hcv
  have he : c * a / b * (w / a) + (b - c * a) / b * 1 = (c * w + (b - c * a)) / b := by
    field_simp
  rw [he] at hcv
  have := mul_le_mul_of_nonneg_left hcv hb0.le
  calc c * (a * Real.log (w / a)) = b * (c * a / b * Real.log (w / a)) := by field_simp
    _ ≤ _ := this

lemma slack_scale (η η' : X → ℝ) (x' : X) (ν : DualVec R X) (c : ℝ) (x : X) (r : R) :
    dualSlack η' x' (scaleDual c ν) x r = c * dualSlack η x' ν x r + (η' x - c * η x) := by
  simp only [dualSlack, scaleDual, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable def realTerm (η : X → ℝ) (x' : X) (P : R → X → ℝ) (μ : DualVec R X) (x : X) (r : R) : ℝ :=
  if η x * P r x = 0 then 0 else η x * Real.log (dualSlack η x' μ x r / η x) * P r x

def Good (η : X → ℝ) (x' : X) (P : R → X → ℝ) (μ : DualVec R X) : Prop :=
  (∀ x ∈ subArms P, ∀ r, 0 ≤ dualSlack η x' μ x r) ∧
    (∀ x ∈ subArms P, ∀ r, η x * P r x ≠ 0 → dualSlack η x' μ x r ≠ 0)

noncomputable def lin (P : R → X → ℝ) (μ : DualVec R X) : ℝ :=
  -(∑ x ∈ optArms P, ∑ r, μ.2.2 r x * P r x) + μ.1 * rewStar P + μ.2.1 * ((subArms P).card : ℝ)

lemma coe_fsum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma sum_bot {ι : Type*} (s : Finset ι) (f : ι → EReal) (i : ι) (hi : i ∈ s) (h : f i = ⊥) :
    ∑ j ∈ s, f j = ⊥ := by
  classical
  rw [← Finset.add_sum_erase s f hi, h, EReal.bot_add]

lemma dualFn_of_good {η : X → ℝ} {x' : X} {P : R → X → ℝ} {μ : DualVec R X} (h : Good η x' P μ) :
    dualFn η x' P μ = ((∑ x ∈ subArms P, ∑ r, realTerm η x' P μ x r + lin P μ : ℝ) : EReal) := by
  unfold dualFn
  rw [if_pos h.1]
  have : ∀ x ∈ subArms P, ∑ r, dualTerm η x' P μ x r = ((∑ r, realTerm η x' P μ x r : ℝ) : EReal) := by
    intro x hx
    rw [coe_fsum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold dualTerm realTerm
    by_cases h0 : η x * P r x = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, if_neg (h.2 x hx r h0)]
  rw [Finset.sum_congr rfl this, ← coe_fsum, EReal.coe_add]
  rfl

lemma good_of_ne_bot {η : X → ℝ} {x' : X} {P : R → X → ℝ} {μ : DualVec R X}
    (h : dualFn η x' P μ ≠ ⊥) : Good η x' P μ := by
  unfold dualFn at h
  by_cases h1 : ∀ x ∈ subArms P, ∀ r, 0 ≤ dualSlack η x' μ x r
  · refine ⟨h1, fun x hx r h0 hs => h ?_⟩
    rw [if_pos h1]
    have ht : dualTerm η x' P μ x r = ⊥ := by
      unfold dualTerm; rw [if_neg h0, if_pos hs]
    have h2 : ∑ r, dualTerm η x' P μ x r = ⊥ := sum_bot _ _ r (Finset.mem_univ r) ht
    rw [sum_bot _ _ x hx h2, EReal.bot_add]
  · rw [if_neg h1] at h; exact absurd rfl h

lemma key {η η' : X → ℝ} {x' : X} {P : R → X → ℝ} {ν : DualVec R X} {c : ℝ} (hc : 0 < c)
    (hη : ∀ x ∈ subArms P, 0 ≤ η x) (hP : ∀ x ∈ subArms P, ∀ r, 0 ≤ P r x)
    (hle : ∀ x ∈ subArms P, c * η x ≤ η' x) :
    (c : EReal) * dualFn η x' P ν ≤ dualFn η' x' P (scaleDual c ν) := by
  by_cases hb : dualFn η x' P ν = ⊥
  · rw [hb, EReal.coe_mul_bot_of_pos hc]; exact bot_le
  have hg := good_of_ne_bot hb
  have hg' : Good η' x' P (scaleDual c ν) := by
    refine ⟨fun x hx r => ?_, fun x hx r h0 => ?_⟩
    · rw [slack_scale η η']
      have := hg.1 x hx r
      have := hle x hx
      nlinarith [mul_nonneg hc.le (hg.1 x hx r)]
    · rw [slack_scale η η']
      have h1 := hg.1 x hx r
      have h2 := hle x hx
      have h3 := hη x hx
      by_cases hz : η x * P r x = 0
      · have hPne : P r x ≠ 0 := fun h => h0 (by rw [h, mul_zero])
        have hη0 : η x = 0 := by
          rcases mul_eq_zero.1 hz with h | h
          · exact h
          · exact absurd h hPne
        have hη' : η' x ≠ 0 := fun h => h0 (by rw [h, zero_mul])
        have : 0 < η' x := lt_of_le_of_ne (by rw [hη0] at h2; simpa using h2) (Ne.symm hη')
        have := mul_nonneg hc.le h1
        rw [hη0]; intro h; linarith
      · have := hg.2 x hx r hz
        have : 0 < dualSlack η x' ν x r := lt_of_le_of_ne h1 (Ne.symm this)
        have := mul_pos hc this
        intro h; linarith
  rw [dualFn_of_good hg, dualFn_of_good hg', ← EReal.coe_mul, EReal.coe_le_coe_iff, mul_add,
    Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun x hx => ?_) (le_of_eq ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 := hg.1 x hx r
    have h2 := hle x hx
    have h3 := hη x hx
    have hp := hP x hx r
    unfold realTerm
    rw [slack_scale η η']
    by_cases hz : η x * P r x = 0
    · rw [if_pos hz, mul_zero]
      by_cases hz' : η' x * P r x = 0
      · rw [if_pos hz']
      · rw [if_neg hz']
        have hPne : P r x ≠ 0 := fun h => hz' (by rw [h, mul_zero])
        have hη0 : η x = 0 := by
          rcases mul_eq_zero.1 hz with h | h
          · exact h
          · exact absurd h hPne
        have hη' : η' x ≠ 0 := fun h => hz' (by rw [h, zero_mul])
        have hpos : 0 < η' x := lt_of_le_of_ne (by rw [hη0] at h2; simpa using h2) (Ne.symm hη')
        rw [hη0, mul_zero, sub_zero]
        have : 1 ≤ (c * dualSlack η x' ν x r + η' x) / η' x := by
          rw [le_div_iff₀ hpos]; nlinarith [mul_nonneg hc.le h1]
        have := Real.log_nonneg this
        positivity
    · have hηne : η x ≠ 0 := fun h => hz (by rw [h, zero_mul])
      have hPne : P r x ≠ 0 := fun h => hz (by rw [h, mul_zero])
      have hηpos : 0 < η x := lt_of_le_of_ne h3 (Ne.symm hηne)
      have hη'pos : 0 < η' x := lt_of_lt_of_le (mul_pos hc hηpos) h2
      have hw : 0 < dualSlack η x' ν x r := lt_of_le_of_ne h1 (Ne.symm (hg.2 x hx r hz))
      rw [if_neg hz, if_neg (mul_ne_zero hη'pos.ne' hPne)]
      have := mul_le_mul_of_nonneg_right
        (real_key c (η x) (η' x) (dualSlack η x' ν x r) hc hηpos h2 hw) hp
      calc c * (η x * Real.log (dualSlack η x' ν x r / η x) * P r x)
          = c * (η x * Real.log (dualSlack η x' ν x r / η x)) * P r x := by ring
        _ ≤ _ := this
  · simp only [lin, scaleDual, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring

lemma scale_scale (c ρ : ℝ) (μ : DualVec R X) : scaleDual c (scaleDual ρ μ) = scaleDual (c * ρ) μ := by
  simp only [scaleDual, mul_assoc, smul_smul]

lemma sup_key {η η' : X → ℝ} {x' : X} {P : R → X → ℝ} {μ : DualVec R X} {c : ℝ} (hc : 0 < c)
    (hη : ∀ x ∈ subArms P, 0 ≤ η x) (hP : ∀ x ∈ subArms P, ∀ r, 0 ≤ P r x)
    (hle : ∀ x ∈ subArms P, c * η x ≤ η' x) (h1 : (1 : EReal) ≤ dualSup η x' P μ) :
    (c : EReal) ≤ dualSup η' x' P μ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hzc : z < c := by exact_mod_cast hz2
  have hall : ∀ ρ : ℝ, 0 ≤ ρ → dualFn η x' P (scaleDual ρ μ) ≤ ((z / c : ℝ) : EReal) := by
    intro ρ hρ
    have hk := key (x' := x') (ν := scaleDual ρ μ) hc hη hP hle
    rw [scale_scale] at hk
    have hk2 : (c : EReal) * dualFn η x' P (scaleDual ρ μ) < (z : EReal) :=
      lt_of_le_of_lt (le_trans hk (le_iSup₂ (f := fun (ρ : ℝ) (_ : 0 ≤ ρ) =>
        dualFn η' x' P (scaleDual ρ μ)) (c * ρ) (mul_nonneg hc.le hρ))) hz1
    induction hd : dualFn η x' P (scaleDual ρ μ) with
    | bot => exact bot_le
    | top =>
      rw [hd, EReal.coe_mul_top_of_pos hc] at hk2
      exact absurd hk2 (not_lt.2 le_top)
    | coe d =>
      rw [hd, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hk2
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hc]
      linarith
  have : dualSup η x' P μ ≤ ((z / c : ℝ) : EReal) := iSup₂_le hall
  have h2 := le_trans h1 this
  have : (1 : ℝ) ≤ z / c := by exact_mod_cast h2
  rw [le_div_iff₀ hc] at this
  linarith

lemma argmin_nonempty {α : Type*} [LinearOrder α] (f : X → α) :
    (argminOn (Finset.univ : Finset X) f).Nonempty := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, by unfold argminOn; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩

lemma argmin_le {α : Type*} [LinearOrder α] (f : X → α) {x : X}
    (hx : x ∈ argminOn (Finset.univ : Finset X) f) (y : X) : f x ≤ f y := by
  unfold argminOn at hx
  exact (Finset.mem_filter.1 hx).2 y (Finset.mem_univ _)

lemma empDist_nonneg (h : History R X) (r : R) (x : X) : 0 ≤ empDist h r x := by
  unfold empDist; positivity

end SB11

open SB11 in
theorem solution {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (Fintype.card X : ℝ))
    {V : Type*} (rules : DusaRules S V) (v : V) (h : History R X) (T : ℕ)
    (hh : IsDusaHistory S ε rules v h) (hX : IsExplorationAt S ε rules v h)
    (hT : h.length + 1 ≤ T) (η : X → ℝ) (hη : etaAt S ε rules v h = some η) :
    (pullCount h (dusaPolicy S ε rules v h) : ℝ)
      ≤ (1 + ε) * Finset.univ.sup' Finset.univ_nonempty (fun x => |η x|) * Real.log T := by
  classical
  obtain ⟨hlen, htest⟩ := hX
  set st := dusaState S ε rules v h with hst
  have hsu : suTarget S ε h st = some η := hη
  -- η is SU-feasible
  have hfeas : IsSUFeasible S (empDist h) st.mu ε η := by
    unfold suTarget shallowUpdate at hsu
    split_ifs at hsu with hex
    have := hex.choose_spec
    rw [Option.some.injEq] at hsu
    rw [hsu] at this
    exact this.1
  have hcard : 1 ≤ Fintype.card X := Fintype.card_pos
  have hlen1 : (1 : ℝ) ≤ (h.length : ℝ) := by exact_mod_cast le_trans hcard hlen
  have hL : 0 < Real.log ((h.length : ℝ) + 1) := Real.log_pos (by linarith)
  have hLT : Real.log ((h.length : ℝ) + 1) ≤ Real.log T := by
    apply Real.log_le_log (by linarith)
    exact_mod_cast hT
  have hc : (0 : ℝ) < 1 + ε := by linarith
  -- some arm is under-sampled
  have hex : ∃ y, rateVec h y < (1 + ε) * η y := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    apply htest
    intro x hx
    exact sup_key hc (fun y _ => hfeas.1 y) (fun y _ r => empDist_nonneg h r y)
      (fun y _ => hno y) (hfeas.2.1 x hx)
  obtain ⟨y, hy⟩ := hex
  have hNy : (pullCount h y : ℝ) < (1 + ε) * η y * Real.log ((h.length : ℝ) + 1) := by
    unfold rateVec at hy
    rwa [div_lt_iff₀ hL] at hy
  have hηy : 0 < η y := by
    have : (0 : ℝ) ≤ (pullCount h y : ℝ) := Nat.cast_nonneg _
    by_contra hneg
    rw [not_lt] at hneg
    have : (1 + ε) * η y * Real.log ((h.length : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le hneg) hL.le
    linarith
  set M := Finset.univ.sup' Finset.univ_nonempty (fun x => |η x|) with hM
  have hMle : ∀ x, η x ≤ M := fun x =>
    le_trans (le_abs_self _) (Finset.le_sup' (fun x => |η x|) (Finset.mem_univ x))
  have hM0 : 0 ≤ M := le_trans hηy.le (hMle y)
  have hB0 : 0 ≤ (1 + ε) * M * Real.log T := by
    have := le_trans hL.le hLT
    positivity
  -- the bar arm
  set xb := rules.barPick v h (argminOn Finset.univ (ratio h (some η))) with hxb
  have hxbmem : xb ∈ argminOn Finset.univ (ratio h (some η)) :=
    rules.barPick_mem v h _ (argmin_nonempty _)
  have hrat : ratio h (some η) xb ≤ ratio h (some η) y := argmin_le _ hxbmem y
  have hraty : ratio h (some η) y = ENNReal.ofReal ((pullCount h y : ℝ) / η y) := by
    show (pullCount h y : ENNReal) / ENNReal.ofReal (η y) = _
    rw [ENNReal.ofReal_div_of_pos hηy, ENNReal.ofReal_natCast]
  have hNb : (pullCount h xb : ℝ) ≤ (1 + ε) * M * Real.log T := by
    by_cases hb : 0 < η xb
    · have hratb : ratio h (some η) xb = ENNReal.ofReal ((pullCount h xb : ℝ) / η xb) := by
        show (pullCount h xb : ENNReal) / ENNReal.ofReal (η xb) = _
        rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_natCast]
      rw [hratb, hraty, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hrat
      have h1 : (pullCount h y : ℝ) / η y < (1 + ε) * Real.log ((h.length : ℝ) + 1) := by
        rw [div_lt_iff₀ hηy]; linarith
      have h2 : (pullCount h xb : ℝ) < (1 + ε) * Real.log ((h.length : ℝ) + 1) * η xb := by
        rw [← div_lt_iff₀ hb]; linarith
      have h3 : (1 + ε) * Real.log ((h.length : ℝ) + 1) * η xb ≤ (1 + ε) * Real.log T * M := by
        have := hMle xb
        have : (1 + ε) * Real.log ((h.length : ℝ) + 1) ≤ (1 + ε) * Real.log T :=
          mul_le_mul_of_nonneg_left hLT hc.le
        exact mul_le_mul this (hMle xb) hb.le (by have := le_trans hL.le hLT; positivity)
      linarith
    · have h0 : ENNReal.ofReal (η xb) = 0 := ENNReal.ofReal_eq_zero.2 (not_lt.1 hb)
      have hN0 : pullCount h xb = 0 := by
        by_contra hne
        have : ratio h (some η) xb = ⊤ := by
          show (pullCount h xb : ENNReal) / ENNReal.ofReal (η xb) = _
          rw [h0]
          exact ENNReal.div_zero (by exact_mod_cast hne)
        rw [this, hraty] at hrat
        exact absurd (top_le_iff.1 hrat) ENNReal.ofReal_ne_top
      rw [hN0]; simpa using hB0
  -- the pulled arm has at most as many pulls as the bar arm
  have hpull : pullCount h (dusaPolicy S ε rules v h) ≤ pullCount h xb := by
    unfold dusaPolicy dusaStep
    rw [if_neg (not_lt.2 hlen), ← hst, if_neg htest]
    simp only [hsu]
    split_ifs with h1 h2
    · exact argmin_le _ (rules.leastPick_mem v h _ (argmin_nonempty _)) xb
    · exact h2
    · exact le_rfl
  calc (pullCount h (dusaPolicy S ε rules v h) : ℝ) ≤ (pullCount h xb : ℝ) := by exact_mod_cast hpull
    _ ≤ _ := hNb
