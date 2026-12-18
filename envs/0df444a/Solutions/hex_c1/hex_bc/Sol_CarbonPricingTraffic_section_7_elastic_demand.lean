-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_elastic_demand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:01.841242+00:00
-- url     : https://prove2.me/submissions/677780af-a9f3-431f-a5d0-7fb993e9de77

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8e.hex_4b.Thm_CarbonPricingTraffic_theorem_3_2
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip}) (o : N.I → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1) (fun p => τ (road x) ⟨ip.1, p⟩)
    let lift : (N.Path → ℝ) → N'.Path → ℝ := fun g ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) 0 (fun p => g ⟨ip.1, p⟩)
    (∀ (g0 : J → N.Path → ℝ), (∀ j ip, 0 ≤ g0 j ip) → ∀ B : J → ℝ, (∀ j, 0 ≤ B j) →
      N'.BudgetImplementable τ' (Inst.constExt fun j => lift (g0 j)) B) ∧
    ∀ (g0 : N.Path → ℝ), (∀ ip, 0 ≤ g0 ip) →
      (∀ B : Unit → ℝ, (∀ j, 0 ≤ B j) → N'.StrictlyImplementable τ' (N'.single (lift g0)) B) ∧
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N'.WE1 τ' (lift g0) t, N'.G1 (lift g0) x = 0 := by
  intro N' road τ' lift
  have hroad : Continuous road := continuous_pi fun ip => continuous_apply _
  have hc : ContinuousOn τ' N'.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    rcases ip with ⟨i, _ | p⟩
    · exact continuousOn_const
    · have hm : Set.MapsTo road N'.feasible {x | ∀ ip, 0 ≤ x ip} :=
        fun x hx ip => hx.1 ⟨ip.1, some ip.2⟩
      exact (continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn (hτ.comp hroad.continuousOn hm)
  let z : N'.Flow := fun ip => Option.elim (ip.2 : Option (N.P ip.1)) (N.d ip.1) (fun _ => 0)
  have hz : z ∈ N'.feasible := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, _ | p⟩
      · exact (N.d_pos i).le
      · exact le_refl (0:ℝ)
    · intro i
      change ∑ p : Option (N.P i), z ⟨i, p⟩ = N.d i
      rw [Fintype.sum_option]
      simp [z]
  have hzero : ∀ g : N.Path → ℝ, ∑ ip, lift g ip * z ip = 0 := by
    intro g
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, _ | p⟩ _
    · show (0:ℝ) * N.d i = 0
      ring
    · show g ⟨i, p⟩ * 0 = 0
      ring
  have hlift : ∀ g : N.Path → ℝ, (∀ ip, 0 ≤ g ip) → ∀ ip, 0 ≤ lift g ip := by
    intro g hg ip
    rcases ip with ⟨i, _ | p⟩
    · exact le_refl (0:ℝ)
    · exact hg _
  refine ⟨?_, ?_⟩
  · intro g0 _ B hB
    refine theorem_3_2 N' τ' hc (fun j => lift (g0 j)) B ⟨hB, z, hz, fun j => ?_⟩
    have := hzero (g0 j)
    unfold Inst.totalExt Inst.constExt
    linarith [hB j]
  · intro g0 hg0
    have hcor := corollary_3_1 N' τ' hc (lift g0) (hlift g0 hg0)
    refine ⟨fun B hB => hcor.1 B ⟨hB, z, hz, fun j => ?_⟩, ?_⟩
    · have := hzero g0
      unfold Inst.totalExt Inst.single
      linarith [hB j]
    · refine ⟨∑ i, |Inst.cor31Term τ' (lift g0) i| + 1, by positivity, fun t ht x hx => ?_⟩
      have hlt : ∀ i, Inst.cor31Term τ' (lift g0) i < t := by
        intro i
        have : |Inst.cor31Term τ' (lift g0) i| ≤ ∑ k, |Inst.cor31Term τ' (lift g0) k| :=
          Finset.single_le_sum (f := fun k => |Inst.cor31Term τ' (lift g0) k|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith [le_abs_self (Inst.cor31Term τ' (lift g0) i)]
      have ht0 : 0 ≤ t := by
        have : 0 ≤ ∑ k, |Inst.cor31Term τ' (lift g0) k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have h1 := hcor.2 t ht0 hlt x hx z hz
      have h2 : N'.G1 (lift g0) z = 0 := hzero g0
      have h3 : 0 ≤ N'.G1 (lift g0) x :=
        Finset.sum_nonneg fun ip _ => mul_nonneg (hlift g0 hg0 ip) (hx.1.1 ip)
      linarith
