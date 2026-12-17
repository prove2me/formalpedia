-- Prove2me | solution 1 for StableFairRandom.theorem_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:34:19.899502+00:00
-- url     : https://prove2.me/submissions/7415ed80-58e0-4b35-b8e1-768e7919250c

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Theorems.hex_73.hex_94.Thm_StableFairRandom_proposition_3_10
open StableFairRandom ConstrainedTrading
private theorem realval (v : WithBot ℝ) (h : v ≠ ⊥) :
    wbToEReal v = ((v.unbotD 0 : ℝ) : EReal) := by
  lift v to ℝ using h
  rfl

private theorem expected {T : Type*} (w : T →₀ ℝ) (g : T → WithBot ℝ)
    (h : ∀ t ∈ w.support, g t ≠ ⊥) :
    lotteryValue g w = ((w.sum fun t l => l * (g t).unbotD 0 : ℝ) : EReal) := by
  classical
  unfold lotteryValue Finsupp.sum
  have castsum (S : Finset T) (f : T → ℝ) :
      ((∑ t ∈ S, f t : ℝ) : EReal) = ∑ t ∈ S, (f t : EReal) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [ha, EReal.coe_add, ih]
  rw [castsum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only
  rw [realval _ (h t ht), EReal.coe_mul]

private theorem expected_le {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ)
    (hd : ∀ t ∈ w.support, g (p t) ≠ ⊥) :
    ((w.sum fun t l => l * (g (p t)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => w.sum fun t l => l * (p t e : ℝ)) := by
  classical
  let μ := w.mapDomain p
  have sum_eq (f : (E → ℤ) → ℝ) :
      (μ.sum fun z l => l * f z) = w.sum fun t l => l * f (p t) :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)
  have pos (z) (hz : z ∈ μ.support) : 0 < μ z := by
    apply lt_of_le_of_ne _ (Ne.symm (Finsupp.mem_support_iff.mp hz))
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    dsimp [μ]
    rw [Finsupp.mapDomain_apply_eq_sum]
    exact Finset.sum_nonneg fun t _ => hw.1 t
  have hgd (z) (hz : z ∈ μ.support) : g z ≠ ⊥ := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact hd t ht
  apply le_sSup
  refine ⟨μ.support, μ, ⟨pos, ?_, fun e => sum_eq _⟩, ?_⟩
  · exact (by simpa [Finsupp.sum] using (sum_eq (fun _ => 1)) : _ = ∑ t ∈ w.support, w t).trans hw.2
  · rw [← sum_eq (fun z => (g z).unbotD 0), ← expected μ g hgd]
    rfl

private theorem support_choice {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p b : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ) (π X : E → ℝ)
    (hp : ∀ t ∈ w.support, 0 ≤ p t ∧ p t ≤ b t ∧ g (p t) ≠ ⊥)
    (hb : ∀ e, w.sum (fun t l => l * (b t e : ℝ)) ≤ X e)
    (hu : lotteryValue (fun t => g (p t)) w = concaveExt g π)
    (hc : π ∈ fracChoice g X) (t : T) (ht : t ∈ w.support) :
    p t ∈ detChoice g (b t) := by
  classical
  refine ⟨(hp t ht).1, (hp t ht).2.1, ?_⟩
  intro z hz hzb
  by_contra! hlt
  let r := Function.update p t z
  have hr (s) (hs : s ∈ w.support) : 0 ≤ r s ∧ r s ≤ b s ∧ g (r s) ≠ ⊥ := by
    by_cases h : s = t
    · subst s
      simpa [r] using And.intro hz (And.intro hzb (ne_bot_of_gt hlt))
    · simpa [r, h] using hp s hs
  let ξ : E → ℝ := fun e => w.sum fun s l => l * (r s e : ℝ)
  have hξ : 0 ≤ ξ := fun e => Finset.sum_nonneg fun s hs =>
    mul_nonneg (hw.1 s) (by change (0 : ℝ) ≤ (r s e : ℝ); exact_mod_cast (show (0 : ℤ) ≤ r s e from (hr s hs).1 e))
  have hξ' : ξ ≤ X := fun e => (Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast (hr s hs).2.1 e) (hw.1 s)).trans (hb e)
  have H := (expected_le w hw r g (fun s hs => (hr s hs).2.2)).trans (hc.2.2 ξ hξ hξ')
  rw [← hu, expected _ _ (fun s hs => (hp s hs).2.2)] at H
  apply (not_lt_of_ge (EReal.coe_le_coe_iff.mp H))
  apply Finset.sum_lt_sum
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (hw.1 s)
    by_cases h : s = t
    · subst s
      simpa [r] using WithBot.unbotD_mono (hp t ht).2.2 hlt.le
    · simp [r, h]
  · refine ⟨t, ht, ?_⟩
    apply mul_lt_mul_of_pos_left _ (lt_of_le_of_ne (hw.1 t) (Ne.symm (Finsupp.mem_support_iff.mp ht)))
    simp only [r, Function.update_self]
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (hp t ht).2.2
    obtain ⟨u, hu'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hlt)
    rw [← hv, ← hu'] at hlt ⊢
    exact_mod_cast hlt

private theorem support_choices {T E : Type*} [DecidableEq E] (w : T →₀ ℝ) (hw : IsDistribution w)
    (p : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ) (q : ℕ) (hg : DomInBox q g)
    (π : E → ℝ) (hd : ∀ t ∈ w.support, g (p t) ≠ ⊥)
    (hm : ∀ e, w.sum (fun t l => l * (p t e : ℝ)) = π e)
    (hu : lotteryValue (fun t => g (p t)) w = concaveExt g π) (t : T) (ht : t ∈ w.support) :
    (π ∈ fracChoice g π → p t ∈ detChoice g (p t)) ∧
    ∀ a : E, π ∈ fracChoice g (π ⊔ Pi.single a (q : ℝ)) →
      p t ∈ detChoice g (p t ⊔ Pi.single a (q : ℤ)) := by
  classical
  have h0 (s) (hs : s ∈ w.support) : 0 ≤ p s := fun e => (hg _ (hd s hs) e).1
  constructor
  · exact fun hc => support_choice w hw p p g π π (fun s hs => ⟨h0 s hs, le_rfl, hd s hs⟩)
      (fun e => (hm e).le) hu hc t ht
  intro a hc
  apply support_choice w hw p (fun s => p s ⊔ Pi.single a (q : ℤ)) g π
    (π ⊔ Pi.single a (q : ℝ)) (fun s hs => ⟨h0 s hs, le_sup_left, hd s hs⟩) _ hu hc t ht
  intro e
  by_cases h : e = a
  · subst e
    apply le_trans _ (show (q : ℝ) ≤ (π ⊔ Pi.single a (q : ℝ)) a by simp)
    calc
      _ ≤ ∑ s ∈ w.support, w s * (q : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (hw.1 s)
        exact_mod_cast (show (p s ⊔ Pi.single a (q : ℤ)) a ≤ (q : ℤ) by simp [(hg _ (hd s hs) a).2])
      _ = ↑q := by rw [← Finset.sum_mul, show ∑ s ∈ w.support, w s = 1 from hw.2, one_mul]
  · apply le_trans _ (le_sup_left (a := π) (b := Pi.single a (q : ℝ)) e)
    rw [← hm]
    apply Finset.sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (hw.1 s)
    exact_mod_cast (show (p s ⊔ Pi.single a (q : ℤ)) e ≤ p s e by
      simp [Pi.single_eq_of_ne h, (hg _ (hd s hs) e).1])

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) (π : I → J → ℝ)
    (hπ : M.ExAnteStable π) :
    (∃ lam, M.IsLottery lam ∧ Induces lam π ∧ M.UtilityPreserving lam π) ∧
    ∀ lam, M.IsLottery lam → Induces lam π → M.UtilityPreserving lam π →
      M.IsExPostStable lam := by
  refine ⟨proposition_3_10 M hM hMN π hπ.1, ?_⟩
  intro lam hl hm hu t ht
  have hw (i : I) := support_choices lam hl.1 (fun x => x i) (M.vW i) M.q
    (hM.2.1 i).1 (π i) (fun x hx => (hl.2 x hx).2.1 i) (hm i) (hu.1 i) t ht
  have hf (j : J) := support_choices lam hl.1 (fun x => col x j) (M.vF j) M.q
    (hM.2.2 j).1 (col π j) (fun x hx => (hl.2 x hx).2.2 j) (fun i => hm i j) (hu.2 j) t ht
  exact ⟨hl.2 t ht, fun i => (hw i).1 (hπ.2.1 i), fun j => (hf j).1 (hπ.2.2.1 j),
    fun i j => (hπ.2.2.2 i j).imp ((hw i).2 j) ((hf j).2 i)⟩
