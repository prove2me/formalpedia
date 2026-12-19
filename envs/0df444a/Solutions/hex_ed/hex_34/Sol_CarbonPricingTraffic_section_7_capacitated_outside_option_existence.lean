-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_capacitated_outside_option_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:09:39.503694+00:00
-- url     : https://prove2.me/submissions/9cce43ef-1d5c-4771-8c3c-a7d6d7402de4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip}) (o : N.I → ℝ → ℝ) (ho : ∀ i, Continuous (o i))
    (C : N.I → ℝ) (hC : ∀ i, 0 ≤ C i) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    ∃ ν : N.I → ℝ, (∀ i, 0 ≤ ν i) ∧ ∃ x : N'.Flow,
      N'.IsWardrop (fun y ip => τ' y ip +
        Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x ∧
      (∀ i, x ⟨i, none⟩ ≤ C i) ∧ ∀ i, ν i * (x ⟨i, none⟩ - C i) = 0 := by
  classical
  intro N' road τ'
  let g' : N.I → N'.Path → ℝ := fun j ip => if ip = (⟨j, none⟩ : N'.Path) then 1 else 0
  have hne : ∀ (i j : N.I) (p : Option (N.P i)), (⟨i, p⟩ : N'.Path) = ⟨j, none⟩ →
      i = j ∧ p = none := by
    intro i j p h
    have h1 := (Sigma.mk.inj_iff.1 h)
    obtain ⟨rfl, h2⟩ := h1
    exact ⟨rfl, eq_of_heq h2⟩
  have htot : ∀ (j : N.I) (y : N'.Flow),
      Inst.totalExt (Inst.constExt g') j y = y ⟨j, none⟩ := by
    intro j y
    simp only [Inst.totalExt, Inst.constExt, g', ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (⟨j, none⟩ : N'.Path) (fun ip => y ip)]
    simp
  have hsur : ∀ (ν : N.I → ℝ) (y : N'.Flow) (ip : N'.Path),
      Inst.pricedCost τ' (Inst.constExt g') ν y ip =
        τ' y ip + Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0) := by
    intro ν y ip
    obtain ⟨i, p⟩ := ip
    simp only [Inst.pricedCost, Inst.constExt, g']
    congr 1
    cases p with
    | none =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg]; · ring
        intro h; exact hji (hne i j none h).1.symm
      · simp
    | some p =>
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]; · ring
      intro h
      exact Option.some_ne_none p (hne i j (some p) h).2
  have hR : ∀ y : N'.Flow, N'.Respects (Inst.constExt g') C y ↔ ∀ i, y ⟨i, none⟩ ≤ C i := by
    intro y
    simp only [Inst.Respects, htot]
    exact Iff.rfl
  have hroad : Continuous road := continuous_pi fun ip => continuous_apply _
  have hroad0 : ∀ x ∈ N'.feasible, ∀ ip, 0 ≤ road x ip := fun x hx ip => hx.1 ⟨ip.1, some ip.2⟩
  have hc : ContinuousOn τ' N'.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    rcases ip with ⟨i, _ | p⟩
    · exact ((ho i).comp (continuous_apply (⟨i, none⟩ : N'.Path))).continuousOn
    · have hm : Set.MapsTo road N'.feasible {x | ∀ ip, 0 ≤ x ip} := hroad0
      exact (continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn (hτ.comp hroad.continuousOn hm)
  -- a feasible flow respecting the capacities: everybody drives on a fixed road path
  have hy : ∃ y ∈ N'.feasible, N'.Respects (Inst.constExt g') C y := by
    let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
    let y : N'.Flow := fun ip => if ip.2 = some (p0 ip.1) then N.d ip.1 else 0
    have hyF : y ∈ N'.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · show 0 ≤ (if ip.2 = some (p0 ip.1) then N.d ip.1 else 0)
        split_ifs
        · exact (N.d_pos _).le
        · exact le_rfl
      · show ∑ p : Option (N.P i), (if p = some (p0 i) then N.d i else 0) = N.d i
        rw [Finset.sum_ite_eq' Finset.univ (some (p0 i)) (fun _ => N.d i)]
        simp
    refine ⟨y, hyF, (hR y).2 fun i => ?_⟩
    show (if (none : Option (N.P i)) = some (p0 i) then N.d i else 0) ≤ C i
    rw [if_neg (Option.some_ne_none (p0 i)).symm]
    exact hC i
  obtain ⟨ν, h0, x, hxW, hxR, hcs⟩ := section_5_3_market_equilibrium_feasible N' τ' hc g' C hy
  have hW : N'.IsWardrop (fun y ip => τ' y ip +
      Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x := by
    have : Inst.pricedCost τ' (Inst.constExt g') ν = (fun y ip => τ' y ip +
        Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) := by
      funext y ip; exact hsur ν y ip
    have hx' : N'.IsWardrop (Inst.pricedCost τ' (Inst.constExt g') ν) x := hxW
    rwa [this] at hx'
  exact ⟨ν, h0, x, hW, (hR x).1 hxR, fun i => by have := hcs i; rw [htot] at this; exact this⟩
