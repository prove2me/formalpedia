-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_minimal_price_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:37:50.057257+00:00
-- url     : https://prove2.me/submissions/d438035f-c228-42ee-a791-acb44c5e5acd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_d3.hex_49.Thm_CarbonPricingTraffic_claim_5_1_general

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : N.Flow → N.Flow) (hg : ContinuousOn g N.feasible)
    (B : ℝ) (hB : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) :
    ∃ t₀ : ℝ, (0 ≤ t₀ ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₀),
        Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) ∧
      ∀ t : ℝ, 0 ≤ t → (∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) → t₀ ≤ t := by
  set L : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ B} with hLdef
  have hS : IsClosed {v : Unit → ℝ | v () ≤ B} :=
    isClosed_le (continuous_apply ()) continuous_const
  have hC := claim_5_1_general N τ hτ (fun (_ : Unit) => g) (fun _ => hg) _ hS
  have hL : L = (fun t : ℝ => fun (_ : Unit) => t) ⁻¹'
      {lam : Unit → ℝ | (∀ j, 0 ≤ lam j) ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) lam,
        (fun j => Inst.totalExt (fun (_ : Unit) => g) j x) ∈ {v : Unit → ℝ | v () ≤ B}} := by
    ext t
    simp only [hLdef, Set.mem_setOf_eq, Set.mem_preimage, forall_const]
  have hLc : IsClosed L := by
    rw [hL]; exact hC.preimage (continuous_pi fun _ => continuous_id)
  have hne : L.Nonempty := hB
  have hbdd : BddBelow L := ⟨0, fun t ht => ht.1⟩
  refine ⟨sInf L, hLc.csInf_mem hne hbdd, fun t ht hx => csInf_le hbdd ⟨ht, hx⟩⟩
