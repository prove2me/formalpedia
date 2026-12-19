-- Prove2me | solution 1 for HumanAIProd.proposition_C_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:58.099567+00:00
-- url     : https://prove2.me/submissions/591b0bf4-b156-41bb-b485-39d03eaa53a6

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma shift {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    (h : ℝ → ℝ → ℝ) (s a : ℝ) (ha : 0 ≤ h s a) :
    effort1 p h γ s a = max (xstar p γ - h s a) 0 ∧
      pstar1 p h γ s a = p (max (xstar p γ) (h s a)) := by
  let x := xstar p γ
  have H : IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ y, 0 ≤ y → p y - γ*y ≤ p t - γ*t} x := by
    apply optimizer
    · exact hp.diff.continuous.sub (continuous_const.mul continuous_id)
    · simpa using growthTail hp 0 (p 0)
  have strict : ∀ y, x < y → p y - γ*y < p x - γ*x := by
    intro y hy
    by_contra! hn
    exact hy.not_ge (H.2 (show y ∈ _ from ⟨H.1.1.trans hy.le, fun z hz => (H.1.2 z hz).trans hn⟩))
  have E : effort1 p h γ s a = max (x - h s a) 0 := by
    rcases le_or_gt (h s a) x with hl | hl
    · rw [max_eq_left (by linarith : 0 ≤ x - h s a)]
      apply identify _ _ (by linarith)
      · intro y hy
        rw [sub_add_cancel]
        linarith [H.1.2 (y+h s a) (add_nonneg hy ha)]
      · intro y hy
        rw [sub_add_cancel]
        linarith [strict (y+h s a) (by linarith)]
    · rw [max_eq_right (by linarith : x - h s a ≤ 0)]
      have dec : ∀ y, 0 < y → p (y+h s a) - γ*y < p (0+h s a) - γ*0 := by
        intro y hy
        have hi := hp.concave.slope_anti_adjacent H.1.1 (show y+h s a ∈ Ici 0 from add_nonneg hy.le ha)
          hl (by linarith)
        have hd : (p (h s a) - p x) / (h s a - x) < γ :=
          (div_lt_iff₀ (sub_pos.mpr hl)).2 (by linarith [strict _ hl])
        have hlt := (div_lt_iff₀ (by linarith : 0 < y+h s a-h s a)).1 (hi.trans_lt hd)
        rw [zero_add]
        linarith
      apply identify _ _ le_rfl _ dec
      intro y hy
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact (dec y hy).le
  refine ⟨E, ?_⟩
  unfold pstar1
  rw [E, ← max_add_add_right, sub_add_cancel, zero_add]

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) :
    (∀ abar q, 0 ≤ abar → 0 < q → q ≤ 1 →
        AntitoneOn (fun s => effortFull p h γ s abar q) (Ici 0) ∧
          MonotoneOn (fun s => prodFull p h γ s abar q) (Ici 0)) ∧
      (∀ s q, 0 ≤ s → 0 < q → q ≤ 1 →
        AntitoneOn (fun abar => effortFull p h γ s abar q) (Ici 0) ∧
          MonotoneOn (fun abar => prodFull p h γ s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effortFull p h γ s abar q) (Ioc 0 1) ∧
          MonotoneOn (fun q => prodFull p h γ s abar q) (Ioc 0 1)) := by
  have comp (s a t b : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : 0 ≤ b)
      (he : h s a ≤ h t b) : effort1 p h γ t b ≤ effort1 p h γ s a ∧
      pstar1 p h γ s a ≤ pstar1 p h γ t b := by
    have L := shift hp h s a (hh.nonneg _ _ hs ha)
    have R := shift hp h t b (hh.nonneg _ _ ht hb)
    rw [L.1, R.1, L.2, R.2]
    exact ⟨max_le_max (sub_le_sub_left he _) le_rfl,
      hp.mono ((hh.nonneg _ _ hs ha).trans (le_max_right _ _))
        ((hh.nonneg _ _ ht hb).trans (le_max_right _ _)) (max_le_max le_rfl he)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a q ha hq hq'
    constructor <;> intro s hs t ht hst
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (comp s a t a hs ha ht ha ((hh.mono_s a ha).monotoneOn hs ht hst)).1 hq.le)
        (mul_le_mul_of_nonneg_left (comp s 0 t 0 hs le_rfl ht le_rfl
          ((hh.mono_s 0 le_rfl).monotoneOn hs ht hst)).1 (sub_nonneg.2 hq'))
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (comp s a t a hs ha ht ha ((hh.mono_s a ha).monotoneOn hs ht hst)).2 hq.le)
        (mul_le_mul_of_nonneg_left (comp s 0 t 0 hs le_rfl ht le_rfl
          ((hh.mono_s 0 le_rfl).monotoneOn hs ht hst)).2 (sub_nonneg.2 hq'))
  · intro s q hs hq hq'
    constructor <;> intro a ha b hb hab
    · exact add_le_add (mul_le_mul_of_nonneg_left
        (comp s a s b hs ha hs hb ((hh.mono_a s hs).monotoneOn ha hb hab)).1 hq.le) le_rfl
    · exact add_le_add (mul_le_mul_of_nonneg_left
        (comp s a s b hs ha hs hb ((hh.mono_a s hs).monotoneOn ha hb hab)).2 hq.le) le_rfl
  · intro s a hs ha
    have H := comp s 0 s a hs le_rfl hs ha ((hh.mono_a s hs).monotoneOn (mem_Ici.mpr le_rfl) ha ha)
    constructor <;> intro q hq r hr hqr
    · unfold effortFull
      nlinarith only [mul_le_mul_of_nonneg_left H.1 (sub_nonneg.2 hqr)]
    · unfold prodFull
      nlinarith only [mul_le_mul_of_nonneg_left H.2 (sub_nonneg.2 hqr)]
