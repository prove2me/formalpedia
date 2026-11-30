-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.path_bounds_and_shapePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:48:34.797929+00:00
-- url     : https://prove2.me/submissions/f216502c-1245-4ba5-afb9-c83149eb7575

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_8b.hex_59.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shapePoly_add_single
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {q n : ℕ} (κ : ℕ → Fin q → ℕ) (ρ : Fin n → Fin q)
    (hstep : ∀ j : Fin n, κ (j.val + 1) = κ j.val + Pi.single (ρ j) 1) :
    ∀ m ≤ n, (∀ b, κ 0 b ≤ κ m b ∧ κ m b ≤ κ 0 b + m) ∧ ∑ b, κ m b = ∑ b, κ 0 b + m ∧
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), (X - C ((κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ)) : ℤ[X]) =
        shapePoly (κ 0) (κ m) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun b => ⟨le_rfl, le_rfl⟩, rfl, ?_⟩
    simp [shapePoly]
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hs : κ (m + 1) = κ m + Pi.single (ρ ⟨m, hm⟩) 1 := hstep ⟨m, hm⟩
    have hb : ∀ b, κ (m + 1) b = κ m b + if b = ρ ⟨m, hm⟩ then 1 else 0 := by
      intro b; rw [hs, Pi.add_apply, Pi.single_apply]
    refine ⟨fun b => ?_, ?_, ?_⟩
    · have := h1 b
      rw [hb b]
      split_ifs <;> omega
    · simp only [hb, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      omega
    · have hf : Finset.univ.filter (fun j : Fin n => j.val < m + 1) =
          insert (⟨m, hm⟩ : Fin n) (Finset.univ.filter (fun j : Fin n => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hf, Finset.prod_insert (by simp), h3, hs, shapePoly_add_single _ _ _ (h1 _).1]
end Formalism.CohomologicalDescent.BinaryFormsExample
