-- Prove2me | solution 1 for Ning2026AFK.exists_zeroSumFree_length
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:59:33.150086+00:00
-- url     : https://prove2.me/submissions/f26e5a67-0d9c-4f51-be79-129210332df2

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option autoImplicit false

namespace Ning2026AFK

theorem units_zeroSumFree (k r : ℕ) :
    ZeroSumFree (fun p : Fin r × Fin (k - 1) => (Pi.single p.1 1 : Fin r → ZMod k)) := by
  classical
  intro T hTne hsum
  obtain ⟨p, hpT⟩ := hTne
  set c := p.1 with hc
  set Tc := T.filter (fun q : Fin r × Fin (k - 1) => q.1 = c) with hTc
  have hpTc : p ∈ Tc := Finset.mem_filter.mpr ⟨hpT, rfl⟩
  have hcard_pos : 1 ≤ Tc.card := Finset.card_pos.mpr ⟨p, hpTc⟩
  -- coordinate c of the sum is the cardinality of the c-fibre, as a cast
  have hcoord : (Tc.card : ZMod k) = 0 := by
    have h := congrFun hsum c
    simp only [Pi.zero_apply] at h
    rw [Finset.sum_apply] at h
    have h2 : ∑ q ∈ T, (Pi.single q.1 (1 : ZMod k) : Fin r → ZMod k) c = (Tc.card : ZMod k) := by
      have h3 : (Tc.card : ZMod k) = ∑ _q ∈ Tc, (1 : ZMod k) := by simp
      rw [h3, hTc, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q.1 = c
      · simp [hq]
      · simp [hq]
    rw [h2] at h
    exact h
  -- the fibre injects via snd into Fin (k-1), so its card is ≤ k-1
  have hinj : Set.InjOn Prod.snd (Tc : Set (Fin r × Fin (k - 1))) := by
    intro q1 hq1 q2 hq2 heq
    have h1 : q1.1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
    have h2 : q2.1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
    cases q1 with | mk a1 b1 =>
    cases q2 with | mk a2 b2 =>
    simp only [] at h1 h2 heq
    simp only [Prod.mk.injEq]
    exact ⟨h1.trans h2.symm, heq⟩
  have hcard_le : Tc.card ≤ k - 1 := by
    have h1 : (Tc.image Prod.snd).card = Tc.card := by
      rw [Finset.card_image_iff]
      intro q1 hq1 q2 hq2 heq
      exact hinj (Finset.mem_coe.mpr hq1) (Finset.mem_coe.mpr hq2) heq
    have h2 : (Tc.image Prod.snd).card ≤ Fintype.card (Fin (k - 1)) :=
      Finset.card_le_univ _
    simp only [Fintype.card_fin] at h2
    omega
  have hkpos : 0 < k := by omega
  have hdvd : k ∣ Tc.card := (ZMod.natCast_eq_zero_iff Tc.card k).mp hcoord
  obtain ⟨m, hm⟩ := hdvd
  have hmpos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  have hle : k ≤ Tc.card := by rw [hm]; exact Nat.le_mul_of_pos_right k hmpos
  omega

theorem exists_zeroSumFree_length (k r : ℕ) :
    ∃ s : Fin (r * (k - 1)) → (Fin r → ZMod k), ZeroSumFree s := by
  classical
  refine ⟨fun i => Pi.single (finProdFinEquiv.symm i).1 1, ?_⟩
  intro T hTne hsum
  set e : Fin (r * (k - 1)) ≃ Fin r × Fin (k - 1) := finProdFinEquiv.symm with he
  have hinj : Function.Injective e := e.injective
  have hne : (T.image e).Nonempty := by
    obtain ⟨p, hpT⟩ := hTne
    exact ⟨e p, Finset.mem_image.mpr ⟨p, hpT, rfl⟩⟩
  apply units_zeroSumFree k r (T.image e) hne
  rw [← hsum]
  rw [Finset.sum_image]
  intro q1 _ q2 _ heq
  exact hinj heq

end Ning2026AFK

theorem solution (k r : ℕ) :
    ∃ s : Fin (r * (k - 1)) → (Fin r → ZMod k), Ning2026AFK.ZeroSumFree s :=
  Ning2026AFK.exists_zeroSumFree_length k r
