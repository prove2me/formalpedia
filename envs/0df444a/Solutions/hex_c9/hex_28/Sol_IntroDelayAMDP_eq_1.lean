-- Prove2me | solution 1 for IntroDelayAMDP.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:08.808316+00:00
-- url     : https://prove2.me/submissions/7b4bb3fc-2fca-4bce-afa0-e78ef7ca4bdf

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_c2.hex_b0.Def_IntroDelayAMDP_regret
import Definitions.hex_43.hex_d2.Def_IntroDelayAMDP_occS
import Definitions.hex_c8.hex_81.Def_IntroDelayAMDP_qFun

open IntroDelayAMDP

namespace DetAuxEq1

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}

lemma vFun_bellman (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (c : St → A → ℝ) (π : St → A → ℝ) (s : St) :
    vFun L P c π s = ∑ a, π s a * qFun L P c π s a := by
  unfold vFun qFun
  obtain ⟨n, hn⟩ : ∃ n, H - L.layer s = n + 1 := ⟨H - L.layer s - 1, by have := L.layer_lt s; omega⟩
  rw [hn]
  simp only [valueIter]
  apply Finset.sum_congr rfl; intro a _
  congr 2
  apply Finset.sum_congr rfl; intro s' _
  by_cases h0 : P s a s' = 0
  · simp [h0]
  · have := hP.2.1 s a s' h0
    unfold vFun
    rw [show H - L.layer s' = n by omega]

lemma occIter_support (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) : ∀ n s, occIter P π L.s0 n s ≠ 0 → L.layer s = n
  | 0, s, h => by
    simp only [occIter] at h
    split_ifs at h with hs
    · rw [hs, L.layer_s0]
    · exact absurd rfl h
  | n + 1, s', h => by
    simp only [occIter] at h
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 : occIter P π L.s0 n s ≠ 0 := by
      intro h0; apply ha; rw [h0]; ring
    have h2 : P s a s' ≠ 0 := by
      intro h0; apply ha; rw [h0]; ring
    rw [hP.2.1 s a s' h2, occIter_support L P hP π n s h1]

theorem eq1 (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πs : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (K : ℕ) :
    regret L P ℓ πs πstar K =
      ∑ s, occS L P πstar s * ∑ k ∈ Finset.range K, ∑ a,
        (πs k s a - πstar s a) * qFun L P (ℓ k) (πs k) s a := by
  -- per-episode performance difference
  have pd : ∀ (c : St → A → ℝ) (π π' : St → A → ℝ),
      vFun L P c π L.s0 - vFun L P c π' L.s0 =
        ∑ s, occS L P π' s * ∑ a, (π s a - π' s a) * qFun L P c π s a := by
    intro c π π'
    set D : St → ℝ := fun s => vFun L P c π s - vFun L P c π' s with hD
    set g : St → ℝ := fun s => ∑ a, (π s a - π' s a) * qFun L P c π s a with hg
    have hrec : ∀ s, D s = g s + ∑ a, π' s a * ∑ s', P s a s' * D s' := by
      intro s
      have hsub : ∀ a, ∑ s', P s a s' * D s' =
          (∑ s', P s a s' * vFun L P c π s') - ∑ s', P s a s' * vFun L P c π' s' := by
        intro a; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s' _
        simp only [hD]; ring
      simp only [hD, hg]
      rw [vFun_bellman L P hP c π s, vFun_bellman L P hP c π' s]
      simp only [qFun]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    set F : ℕ → ℝ := fun n => ∑ s, occIter P π' L.s0 n s * D s with hF
    have hstep : ∀ n, F n = (∑ s, occIter P π' L.s0 n s * g s) + F (n + 1) := by
      intro n
      simp only [hF, occIter]
      conv_lhs => arg 2; ext s; rw [hrec s]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro s' _
      ring
    have hF0 : F 0 = D L.s0 := by
      simp [hF, occIter]
    have hFH : F H = 0 := by
      simp only [hF]
      apply Finset.sum_eq_zero; intro s _
      by_cases h0 : occIter P π' L.s0 H s = 0
      · simp [h0]
      · have := occIter_support L P hP π' H s h0; have := L.layer_lt s; omega
    have htel : ∀ n, F 0 = (∑ m ∈ Finset.range n, ∑ s, occIter P π' L.s0 m s * g s) + F n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [ih, hstep n, Finset.sum_range_succ]; ring
    have h1 : D L.s0 = ∑ m ∈ Finset.range H, ∑ s, occIter P π' L.s0 m s * g s := by
      rw [← hF0, htel H, hFH, add_zero]
    show D L.s0 = _
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_eq_single (L.layer s)]
    · rfl
    · intro m _ hm
      by_cases h0 : occIter P π' L.s0 m s = 0
      · simp [h0]
      · exact absurd (occIter_support L P hP π' m s h0).symm hm
    · intro h; exact absurd (Finset.mem_range.2 (L.layer_lt s)) h
  unfold regret
  simp_rw [pd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]

end DetAuxEq1

theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πs : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (K : ℕ) :
    regret L P ℓ πs πstar K =
      ∑ s, occS L P πstar s * ∑ k ∈ Finset.range K, ∑ a,
        (πs k s a - πstar s a) * qFun L P (ℓ k) (πs k) s a :=
  DetAuxEq1.eq1 L P hP ℓ πs πstar K
