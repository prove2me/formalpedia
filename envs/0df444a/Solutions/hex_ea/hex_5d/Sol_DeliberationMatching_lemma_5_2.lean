-- Prove2me | solution 1 for DeliberationMatching.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:15.449619+00:00
-- url     : https://prove2.me/submissions/cfe6c035-422e-4eef-a3fb-5d889cf5c951

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance
import Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel

set_option autoImplicit false

open DeliberationMatching

private lemma abs_le_sup {V : Type} {s : Finset V} (f : V → ℝ) {i : V} (hi : i ∈ s) :
    |f i| ≤ supNormOn s f := by
  have h := Finset.le_sup (f := fun j => ‖f j‖₊) hi
  simpa [Real.norm_eq_abs, supNormOn] using (show (‖f i‖₊ : ℝ) ≤ supNormOn s f from h)

private lemma sup_bound {V : Type} {s : Finset V} {f : V → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, |f i| ≤ b) : supNormOn s f ≤ b := by
  change (s.sup fun i => ‖f i‖₊ : NNReal) ≤ (⟨b, hb⟩ : NNReal)
  apply Finset.sup_le
  intro i hi
  change (‖f i‖₊ : ℝ) ≤ b
  simpa [Real.norm_eq_abs] using h i hi

private lemma realize {V : Type} [Fintype V] (p : Cand3 → V → ℝ)
    (h : ∀ a b i j, |p a i - p b i| ≤ p a j + p b j) :
    ∃ D : V ⊕ Cand3 → V ⊕ Cand3 → ℝ, IsPseudometric D ∧ ∀ v c, vcDist D v c = p c v := by
  let f : V ⊕ Cand3 → Cand3 → ℝ := Sum.elim (fun i a => p a i) (fun a b => dist (p a) (p b))
  refine ⟨fun x y => dist (f x) (f y), ⟨fun x => dist_self _, fun x y => dist_comm _ _,
    fun x y z => dist_triangle _ _ _⟩, ?_⟩
  intro v c
  have pos (a : Cand3) : 0 ≤ p a v := by linarith [h a a v v, abs_nonneg (p a v - p a v)]
  change dist (fun a => p a v) (fun a => dist (p c) (p a)) = p c v
  apply le_antisymm
  · apply (dist_pi_le_iff (pos c)).mpr
    intro b
    have hi : dist (p c) (p b) ≤ p c v + p b v := by
      apply (dist_pi_le_iff (add_nonneg (pos c) (pos b))).mpr
      intro i
      rw [Real.dist_eq]
      exact h c b i v
    have lo := dist_le_pi_dist (p c) (p b) v
    rw [Real.dist_eq] at lo ⊢
    exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp lo).1]⟩
  · simpa [Real.dist_eq, abs_of_nonneg (pos c)] using
      dist_le_pi_dist (fun a => p a v) (fun a => dist (p c) (p a)) c

theorem solution {V : Type} [Fintype V] (X Y Z : V → ℝ) :
    (∃ D : V ⊕ Cand3 → V ⊕ Cand3 → ℝ, IsPseudometric D ∧
        ∀ v, vcDist D v Cand3.C = Z v ∧ vcDist D v Cand3.A = Z v - X v ∧
          vcDist D v Cand3.B = Z v + Y v) ↔
      ∀ v, zminOn Finset.univ X Y v ≤ Z v := by
  constructor
  · rintro ⟨D, ⟨hd, hs, ht⟩, h⟩ v
    have bound (a b : Cand3) (f : V → ℝ) (hf : ∀ i, f i = vcDist D i a - vcDist D i b) :
        supNormOn Finset.univ f ≤ vcDist D v a + vcDist D v b := by
      have hp (c : Cand3) : 0 ≤ vcDist D v c := by
        unfold vcDist
        linarith [hd (.inl v), hs (.inl v) (.inr c), ht (.inl v) (.inr c) (.inl v)]
      apply sup_bound (add_nonneg (hp a) (hp b))
      intro i _
      rw [hf]
      unfold vcDist
      have hu := ht (.inr a) (.inl v) (.inr b)
      rw [hs (.inr a) (.inl v)] at hu
      apply abs_le.mpr
      constructor <;> linarith [hs (.inr a) (.inr b), ht (.inl i) (.inr a) (.inr b),
        ht (.inl i) (.inr b) (.inr a)]
    have hx := bound .C .A X (fun i => by rw [(h i).1, (h i).2.1]; ring)
    have hy := bound .B .C Y (fun i => by rw [(h i).1, (h i).2.2]; ring)
    have hz := bound .B .A (X + Y) (fun i => by rw [Pi.add_apply, (h i).2.1, (h i).2.2]; ring)
    simp only [(h v).1, (h v).2.1, (h v).2.2] at hx hy hz
    unfold zminOn
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · intro h
    let p : Cand3 → V → ℝ := fun c i => match c with
      | .A => Z i - X i
      | .C => Z i
      | .B => Z i + Y i
    have hh (a b : Cand3) (i j : V) : |p a i - p b i| ≤ p a j + p b j := by
      have hj := h j
      unfold zminOn at hj
      rw [max_le_iff, max_le_iff] at hj
      obtain ⟨⟨ha,hb⟩,hc⟩ := hj
      have hxi := abs_le.mp (abs_le_sup X (Finset.mem_univ i))
      have hyi := abs_le.mp (abs_le_sup Y (Finset.mem_univ i))
      have hsi := abs_le.mp (abs_le_sup (X + Y) (Finset.mem_univ i))
      have hxj := abs_le.mp (abs_le_sup X (Finset.mem_univ j))
      have hyj := abs_le.mp (abs_le_sup Y (Finset.mem_univ j))
      simp only [Pi.add_apply] at hsi
      cases a <;> cases b <;> simp only [p, abs_le] <;> constructor <;> linarith
    obtain ⟨D, hd, he⟩ := realize p hh
    exact ⟨D, hd, fun v => ⟨he v .C, he v .A, he v .B⟩⟩
