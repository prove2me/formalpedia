-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_minimum_feasible_emission
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:00:15.440563+00:00
-- url     : https://prove2.me/submissions/08105e02-6c51-4823-ae94-7d710ada3dfa

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (g0 : N.Path → ℝ) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    (∀ x ∈ N.feasible, ∑ i, N.d i * m i ≤ N.G1 g0 x) ∧
    (∃ x ∈ N.feasible, N.G1 g0 x = ∑ i, N.d i * m i) ∧
    ∀ x ∈ N.feasible, (N.G1 g0 x = ∑ i, N.d i * m i ↔ ∀ ip, 0 < x ip → g0 ip = m ip.1) := by
  classical
  intro m
  have hm : ∀ ip : N.Path, m ip.1 ≤ g0 ip := by
    rintro ⟨i, p⟩
    exact Finset.inf'_le _ (Finset.mem_univ p)
  -- G(x) - ∑ d_i m_i = ∑ x_ip (g_ip - m_i)
  have hid : ∀ x ∈ N.feasible, N.G1 g0 x - ∑ i, N.d i * m i = ∑ ip, x ip * (g0 ip - m ip.1) := by
    intro x hx
    have hd : ∀ i, N.d i * m i = ∑ p : N.P i, x ⟨i, p⟩ * m i := by
      intro i; rw [← Finset.sum_mul, hx.2 i]
    simp_rw [hd]
    have hs : ∑ i, ∑ p : N.P i, x ⟨i, p⟩ * m i = ∑ ip : N.Path, x ip * m ip.1 :=
      (Fintype.sum_sigma (fun ip : N.Path => x ip * m ip.1)).symm
    rw [hs, Inst.G1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ip _ => ?_
    ring
  have hnn : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ x ip * (g0 ip - m ip.1) := fun x hx ip =>
    mul_nonneg (hx.1 ip) (by linarith [hm ip])
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · have := hid x hx
    have : 0 ≤ ∑ ip, x ip * (g0 ip - m ip.1) := Finset.sum_nonneg fun ip _ => hnn x hx ip
    linarith
  · -- all-or-nothing flow on argmin paths
    have hp : ∀ i, ∃ p : N.P i, g0 ⟨i, p⟩ = m i := fun i => by
      obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun p : N.P i => g0 ⟨i, p⟩)
      exact ⟨p, hp.symm⟩
    choose pstar hpstar using hp
    let x : N.Flow := fun ip => if ip.2 = pstar ip.1 then N.d ip.1 else 0
    have hxF : x ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · show 0 ≤ (if ip.2 = pstar ip.1 then N.d ip.1 else 0)
        split_ifs
        · exact (N.d_pos _).le
        · exact le_rfl
      · show ∑ p : N.P i, (if p = pstar i then N.d i else 0) = N.d i
        rw [Finset.sum_ite_eq' Finset.univ (pstar i) (fun _ => N.d i)]
        simp
    refine ⟨x, hxF, ?_⟩
    have := hid x hxF
    have hz : ∑ ip, x ip * (g0 ip - m ip.1) = 0 := by
      refine Finset.sum_eq_zero fun ip _ => ?_
      obtain ⟨i, p⟩ := ip
      show (if p = pstar i then N.d i else 0) * (g0 ⟨i, p⟩ - m i) = 0
      split_ifs with h
      · subst h; rw [hpstar]; ring
      · ring
    linarith
  · rw [← sub_eq_zero, hid x hx]
    constructor
    · intro h0 ip hpos
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ip _ => hnn x hx ip).1 h0 ip
        (Finset.mem_univ ip)
      rcases mul_eq_zero.1 hall with h | h
      · exact absurd h hpos.ne'
      · linarith
    · intro h
      refine Finset.sum_eq_zero fun ip _ => ?_
      rcases (hx.1 ip).lt_or_eq with hpos | hzero
      · rw [h ip hpos]; ring
      · rw [← hzero]; ring
