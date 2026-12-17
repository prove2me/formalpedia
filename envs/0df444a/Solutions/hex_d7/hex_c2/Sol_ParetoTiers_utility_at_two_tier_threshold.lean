-- Prove2me | solution 1 for ParetoTiers.utility_at_two_tier_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:01:26.270793+00:00
-- url     : https://prove2.me/submissions/6d65039c-c985-4567-ace3-9e74b5a4b154

import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set
open ParetoTiers
private theorem primitive_const {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ioc a b, f x = c) : (∫ x in a..b, f x) = (b-a)*c := by
  calc
    _ = ∫ _ in a..b, c := intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x hx => hf x (by simpa [uIoc_of_le hab] using hx)))
    _ = _ := by simp

theorem solution (T : TypeDist) (F : Measure ℝ) (t L H : ℝ) (ht : t ∈ Icc T.lo T.hi)
    (hL : ∀ x ∈ Ioc T.lo t, alloc T F x = L)
    (hH : ∀ x ∈ Ioc t T.hi, alloc T F x = H) :
    utility T F t = t * (T.G t * L + (1 - T.G t) * H) := by
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlow (x : ℝ) (hx : x ∈ Icc T.lo t) :
      (∫ s in T.lo..x, alloc T F s) = (x-T.lo)*L :=
    primitive_const hx.1 fun y hy => hL y ⟨hy.1, hy.2.trans hx.2⟩
  have htop (x : ℝ) (hx : x ∈ Icc t T.hi) :
      (∫ s in T.lo..x, alloc T F s) = (t-T.lo)*L + (x-t)*H := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((alloc_mono T F).intervalIntegrable (a := T.lo) (b := t)) ((alloc_mono T F).intervalIntegrable (a := t) (b := x)),
      hlow t ⟨ht.1, le_rfl⟩, primitive_const hx.1 (fun y hy => hH y ⟨hy.1, hy.2.trans hx.2⟩)]
  let f := fun r => (r * alloc T F r - ∫ s in T.lo..r, alloc T F s) * T.g r
  have he₁ : ∀ x ∈ Ioc T.lo t, f x = (T.lo * L) * T.g x := by
    intro x hx
    dsimp [f]
    rw [hL x hx, hlow x ⟨hx.1.le,hx.2⟩]; ring
  have he₂ : ∀ x ∈ Ioc t T.hi, f x = (t * (H-L) + T.lo * L) * T.g x := by
    intro x hx
    dsimp [f]
    rw [hH x hx, htop x ⟨hx.1.le,hx.2⟩]; ring
  have onPiece (a b c : ℝ) (hab : a ≤ b) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi)
      (he : ∀ x ∈ Ioc a b, f x = c * T.g x) :
      IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = c * ∫ x in a..b, T.g x := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc a b → f x = c * T.g x :=
      Filter.Eventually.of_forall (fun x hx => he x (by simpa [uIoc_of_le hab] using hx))
    exact ⟨((hg a b ha hb).const_mul c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun x hx h => (hx h).symm)),
      (intervalIntegral.integral_congr_ae hae).trans (intervalIntegral.integral_const_mul ..)⟩
  have h₁ := onPiece _ _ _ ht.1 ⟨le_rfl,T.lo_lt_hi.le⟩ ht he₁
  have h₂ := onPiece _ _ _ ht.2 ht ⟨T.lo_lt_hi.le,le_rfl⟩ he₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ht) (hg _ _ ht ⟨T.lo_lt_hi.le,le_rfl⟩)
  rw [T.g_integral] at hadd
  change (∫ x in T.lo..T.hi, f x) + _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2,h₂.2, hlow t ⟨ht.1,le_rfl⟩]
  simp only [TypeDist.G, min_eq_left ht.2,max_eq_right ht.1]
  rw [show (∫ x in t..T.hi, T.g x) = 1 - ∫ x in T.lo..t,T.g x by linarith]
  ring
