-- Prove2me | solution 1 for NearOptOWF.claim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:24:57.708417+00:00
-- url     : https://prove2.me/submissions/a38fdd01-3c96-4d60-9e34-3a525975f4df

import Mathlib
import Definitions.hex_21.hex_49.Def_LaconicBarrier_MCircuit
import Definitions.hex_3b.hex_d4.Def_KarpLiptonOM_Circuit_eval
import Definitions.hex_99.hex_37.Def_LaconicBarrier_coinAvg
import Definitions.hex_5f.hex_ea.Def_HybridXorLift_tvDist
import Definitions.hex_e3.hex_94.Def_NearOptOWF_idealDist

section
namespace NearOptOWF
open LaconicBarrier

namespace Dev.Claims

lemma take_ofFn {N r : ℕ} (hr : r ≤ N) (z : Fin N → Bool) :
    (List.ofFn z).take r = List.ofFn (fun i : Fin r => z (Fin.castLE hr i)) := by
  apply List.ext_getElem
  · simp [hr]
  · intro i h1 h2
    simp

open Classical in
lemma event_le {X : Type} [Fintype X] (p q : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (A : X → Prop) :
    (∑ x, if A x then p x else 0) ≤ (∑ x, if A x then q x else 0) + HybridXorLift.tvDist p q := by
  unfold HybridXorLift.tvDist
  have key : ∀ x, 2 * ((if A x then p x else 0) - (if A x then q x else 0)) ≤
      |p x - q x| + (p x - q x) := by
    intro x
    split_ifs
    · linarith [le_abs_self (p x - q x)]
    · linarith [neg_le_abs (p x - q x)]
  have := Finset.sum_le_sum (s := Finset.univ) (fun x _ => key x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hp, hq] at this
  linarith

lemma coinAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ r, f r ≤ g r) :
    coinAvg m f ≤ coinAvg m g := by
  unfold coinAvg
  gcongr with r
  exact h r

lemma coinAvg_const (m : ℕ) (c : ℝ) : coinAvg m (fun _ => c) = c := by
  simp [coinAvg, Finset.card_univ]

lemma coinAvg_sub (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => f r - g r) = coinAvg m f - coinAvg m g := by
  simp [coinAvg, Finset.sum_sub_distrib, sub_div]

end Dev.Claims

open Dev.Claims

open Classical in
theorem chk_claim_4_8 (N m r a : ℕ) (hr : r ≤ N) (φ : KarpLiptonOM.Circuit r)
    (hφ : ∀ u : Fin r → Bool, φ.eval (List.ofFn u) = false)
    (Gs : (Fin a → Bool) → MCircuit N) (P : (Fin a → Bool) → (Fin m → Bool) → MCircuit N)
    (hP : ∀ (k : Fin a → Bool) (y : Fin m → Bool) (x : Fin N → Bool),
      (P k y).eval (List.ofFn x) =
        if φ.eval ((List.ofFn x).take r) = true then List.ofFn y else (Gs k).eval (List.ofFn x))
    (D : MCircuit N → List Bool → Option (Fin N → Bool) → ℝ)
    (hD0 : ∀ g y o, 0 ≤ D g y o) (hD1 : ∀ g y, ∑ o, D g y o = 1)
    (s η : ℝ)
    (hs : s ≤ coinAvg a fun k => coinAvg m fun y => ∑ z : Fin N → Bool,
      if (Gs k).eval (List.ofFn z) = List.ofFn y then D (Gs k) (List.ofFn y) (some z) else 0)
    (hη : ∀ k y, HybridXorLift.tvDist (D (Gs k) (List.ofFn y)) (D (P k y) (List.ofFn y)) ≤ η) :
    s - η ≤ coinAvg a fun k => coinAvg m fun y => ∑ z : Fin N → Bool,
      if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
        D (P k y) (List.ofFn y) (some z) else 0 := by
  have hφf : ∀ z : Fin N → Bool, φ.eval ((List.ofFn z).take r) = false := by
    intro z
    rw [take_ofFn hr]
    exact hφ _
  have hPG : ∀ k y (z : Fin N → Bool), (P k y).eval (List.ofFn z) = (Gs k).eval (List.ofFn z) := by
    intro k y z
    rw [hP, hφf z]
    simp
  have step : ∀ k y, (∑ z : Fin N → Bool,
        if (Gs k).eval (List.ofFn z) = List.ofFn y then D (Gs k) (List.ofFn y) (some z) else 0) - η ≤
      ∑ z : Fin N → Bool,
        if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
          D (P k y) (List.ofFn y) (some z) else 0 := by
    intro k y
    have h := event_le (D (Gs k) (List.ofFn y)) (D (P k y) (List.ofFn y)) (hD1 _ _) (hD1 _ _)
      (fun o => ∃ z, o = some z ∧ (Gs k).eval (List.ofFn z) = List.ofFn y)
    simp only [Fintype.sum_option, reduceCtorEq, false_and, exists_false, if_false, zero_add,
      Option.some.injEq, exists_eq_left'] at h
    have e : (∑ z : Fin N → Bool,
        if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
          D (P k y) (List.ofFn y) (some z) else 0) = ∑ z : Fin N → Bool,
        if (Gs k).eval (List.ofFn z) = List.ofFn y then D (P k y) (List.ofFn y) (some z) else 0 := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [hPG k y z, hφf z]
      simp
    rw [e]
    have := hη k y
    linarith
  have := coinAvg_mono (m := a) (fun k => coinAvg_mono (m := m) (fun y => step k y))
  simp only [coinAvg_sub, coinAvg_const] at this
  linarith

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_claim_4_8 := @NearOptOWF.chk_claim_4_8
