-- Prove2me | solution 1 for AgnosticTNS.Aux.PRS.product_states_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:09.119003+00:00
-- url     : https://prove2.me/submissions/ed98fd5a-597f-4f73-9edc-3ebabdcbcf11

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Theorems.hex_fa.hex_c3.Thm_AgnosticTNS_Aux_PRD_product_states
import Theorems.hex_53.hex_9a.Thm_AgnosticTNS_Aux_MON_tns_class_mono

open AgnosticTNS

theorem solution {n : ℕ} (d χ : ℕ) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (f : Fin n → Fin d → ℂ) (hf : ∑ x : Fin n → Fin d, ‖∏ v, f v (x v)‖ ^ 2 = 1) :
    (fun i => ∏ v, f v (i v)) ∈ TNSchi d G χ ∧
    (∀ (hd : 0 < d), (fun i : Fin n → Fin d => if i = (fun _ => ⟨0, hd⟩) then (1 : ℂ) else 0) ∈
      TNSchi d G χ) := by
  have hprod : ∀ g : Fin n → Fin d → ℂ, ∑ x : Fin n → Fin d, ‖∏ v, g v (x v)‖ ^ 2 = 1 →
      (fun i => ∏ v, g v (i v)) ∈ TNSchi d G χ := by
    intro g hg
    have h0 : (fun i => ∏ v, g v (i v)) ∈ TNSchi d (⊥ : SimpleGraph (Fin n)) χ := by
      rw [(AgnosticTNS.Aux.PRD.product_states d χ).2]
      exact ⟨⟨g, rfl⟩, hg⟩
    exact (AgnosticTNS.Aux.MON.tns_class_mono d χ hχ).1 n ⊥ G bot_le h0
  refine ⟨hprod f hf, fun hd => ?_⟩
  let g : Fin n → Fin d → ℂ := fun _ a => if a = ⟨0, hd⟩ then 1 else 0
  have hg : (fun i : Fin n → Fin d => if i = (fun _ => ⟨0, hd⟩) then (1 : ℂ) else 0) =
      fun i => ∏ v, g v (i v) := by
    funext i
    by_cases h : i = fun _ => ⟨0, hd⟩
    · subst h; simp [g]
    · rw [if_neg h]
      obtain ⟨v, hv⟩ : ∃ v, i v ≠ ⟨0, hd⟩ := by
        by_contra hc; push Not at hc; exact h (funext hc)
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g, hv])).symm
  rw [hg]
  apply hprod g
  have hx : ∀ x : Fin n → Fin d, ∏ v, g v (x v) =
      (fun i : Fin n → Fin d => if i = (fun _ => ⟨0, hd⟩) then (1 : ℂ) else 0) x :=
    fun x => (congrFun hg x).symm
  simp only [hx]
  rw [Finset.sum_eq_single (fun _ => ⟨0, hd⟩)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h
