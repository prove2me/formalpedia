-- Prove2me | solution 1 for TimePriorityAuction.sec4_linear_closed_forms
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:11.324856+00:00
-- url     : https://prove2.me/submissions/4a0aa166-f024-4319-a649-094bac568a8f

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff

set_option autoImplicit false

open TimePriorityAuction Set Filter Topology

private lemma profile {N : ℕ} (hN : 3 ≤ N) (V k : ℝ) (C : ℝ → ℝ) :
    IsSymBaselineNE N V C k ↔ 0 ≤ k ∧ ∀ y : ℝ, 0 ≤ y →
      V * (y / (y + (N - 1 : ℝ) * k)) - C y ≤ V * (k / (k + (N - 1 : ℝ) * k)) - C k := by
  have dev (i : Fin N) (y : ℝ) :
      baselinePayoff N V C i (Function.update (fun _ => k) i y) =
        V * (y / (y + (N - 1 : ℝ) * k)) - C y := by
    unfold baselinePayoff
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have e : ∑ j ∈ Finset.univ.erase i, Function.update (fun _ => k) i y j =
        ∑ _j ∈ Finset.univ.erase i, k := Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [e, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have orig (i : Fin N) : baselinePayoff N V C i (fun _ => k) =
      V * (k / (k + (N - 1 : ℝ) * k)) - C k := by
    simp [baselinePayoff, show k + (N - 1 : ℝ) * k = N * k by ring]
  let i : Fin N := ⟨0, by omega⟩
  constructor
  · intro h
    refine ⟨h.1 i, fun y hy => ?_⟩
    rw [← dev i, ← orig i]
    exact h.2 i y hy
  · rintro ⟨hk,h⟩
    refine ⟨fun _ => hk, fun j y hy => ?_⟩
    rw [dev, orig]
    exact h y hy

private lemma necessary {N : ℕ} (hN : 3 ≤ N) {V k : ℝ} (hV : 0 < V) {C D : ℝ → ℝ}
    (h0 : ContinuousWithinAt C (Ici 0) 0) (hd : ∀ x, 0 < x → HasDerivAt C (D x) x)
    (h : IsSymBaselineNE N V C k) :
    0 < k ∧ k * D k = V * (N - 1 : ℝ) / (N : ℝ)^2 := by
  obtain ⟨hk,hr⟩ := (profile hN V k C).mp h
  have hp : 0 < k := by
    rcases hk.eq_or_lt with rfl | hpos
    · have ht : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) := h0.mono Ioi_subset_Ici_self
      obtain ⟨y,hy,hc⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (ht.eventually (gt_mem_nhds
        (show C 0 < V + C 0 by linarith)))).exists
      change 0 < y at hy
      have := hr y hy.le
      simp [hy.ne'] at this
      linarith
    · exact hpos
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  let a := (N - 1 : ℝ) * k
  have ha : 0 < a := mul_pos (by linarith) hp
  have hm : IsLocalMax (fun y => V * (y / (y+a)) - C y) k := by
    filter_upwards [Ici_mem_nhds hp] with y hy using hr y hy
  have he := hm.hasDerivAt_eq_zero ((((hasDerivAt_id' k).div
    ((hasDerivAt_id' k).add_const a) (add_pos hp ha).ne').const_mul V).sub (hd k hp))
  have hka : k + a = N * k := by unfold a; ring
  rw [hka, sub_eq_zero] at he
  refine ⟨hp, ?_⟩
  rw [← he]
  field_simp

private lemma sufficient {N : ℕ} (hN : 3 ≤ N) {V k d : ℝ} (hV : 0 < V) {C : ℝ → ℝ}
    (hk : 0 < k) (hd : k * d = V * (N - 1 : ℝ) / (N : ℝ)^2)
    (ht : ∀ y : ℝ, 0 ≤ y → d * (y-k) ≤ C y - C k) : IsSymBaselineNE N V C k := by
  refine (profile hN V k C).mpr ⟨hk.le, fun y hy => ?_⟩
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  let a := (N - 1 : ℝ) * k
  have ha : 0 < a := mul_pos (by linarith) hk
  have hya := add_pos_of_nonneg_of_pos hy ha
  have hka : k + a = N * k := by unfold a; ring
  have he : V * (k / (k+a)) + d * (y-k) - V * (y / (y+a)) =
      V * a * (y-k)^2 / ((N*k)^2 * (y+a)) := by
    rw [hka, show d = V * (N - 1 : ℝ) / (N : ℝ)^2 / k from
      (eq_div_iff hk.ne').mpr (by rw [mul_comm, hd])]
    field_simp
    unfold a
    ring
  have hge := he.ge.trans' (by positivity : 0 ≤ V * a * (y-k)^2 / ((N*k)^2 * (y+a)))
  change V * (y / (y+a)) - C y ≤ V * (k / (k+a)) - C k
  linarith [ht y hy]

theorem solution (N : ℕ) (hN : 3 ≤ N) (V C : ℝ) (hV : 0 < V) (hC : 0 < C) :
    (∀ k : ℝ, IsSymBaselineNE N V (fun x => C * x) k ↔
      k = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) ∧
    ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) = ((N : ℝ) - 1) / N * (V / C) ∧
      baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / N - C * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) ∧
      baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / (N : ℝ) ^ 2 ∧
      (N : ℝ) * baselineValue N V (fun x => C * x) (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) =
        V / N ∧
      V - (N : ℝ) * baselineValue N V (fun x => C * x)
          (((N : ℝ) - 1) / (N : ℝ) ^ 2 * (V / C)) = ((N : ℝ) - 1) / N * V) := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  have hm : (0 : ℝ) < N - 1 := by linarith
  let k := ((N : ℝ) - 1) / (N : ℝ)^2 * (V / C)
  have hk : 0 < k := by unfold k; positivity
  have he : k * C = V * (N - 1 : ℝ) / (N : ℝ)^2 := by unfold k; field_simp
  constructor
  · intro x
    constructor
    · intro hx
      have hf := necessary hN hV (D := fun _ => C) (by fun_prop)
        (fun y _ => by simpa using (hasDerivAt_id' y).const_mul C) hx
      exact mul_right_cancel₀ hC.ne' (hf.2.trans he.symm)
    · rintro rfl
      exact sufficient hN hV hk he (fun y _ => le_of_eq (by ring))
  · have hval : baselineValue N V (fun x => C * x) k = V / N - C * k := by
      unfold baselineValue
      field_simp
    have hv2 : baselineValue N V (fun x => C * x) k = V / (N : ℝ)^2 := by
      rw [hval, mul_comm C, he]
      field_simp
      <;> ring
    refine ⟨?_,hval,hv2,?_,?_⟩
    · field_simp
    · rw [hv2]
      field_simp
    · rw [hv2]
      field_simp
      <;> ring
