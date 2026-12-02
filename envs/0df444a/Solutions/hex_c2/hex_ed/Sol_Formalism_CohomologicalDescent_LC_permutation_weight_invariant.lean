-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.permutation_weight_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:42:20.788213+00:00
-- url     : https://prove2.me/submissions/cec752bd-7517-4b74-8cd2-302e30afecd2

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Theorems.hex_70.hex_34.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_jucysMurphy_of_commute
import Theorems.hex_14.hex_c3.Thm_Formalism_CohomologicalDescent_LC_commute_casimir_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem solution : PermXWt := by
  intro K P M q _ _ _ _ EM n lam2 c z σ hz
  have h0 : ∀ a b, Commute (permX K σ : Module.End K (Tens (Fin q) P M n)) (onM K (EM a b)) :=
    fun a b => LinearMap.ext fun x => funext fun g => rfl
  have h1 : ∀ (j : Fin n) (a b : Fin q),
      Commute (permX K σ : Module.End K (Tens (Fin q) P M n)) (unitY K j a b) := by
    intro j a b
    refine LinearMap.ext fun x => funext fun g => ?_
    simp only [Module.End.mul_apply, unitY, permX, LinearMap.pi_apply, LinearMap.funLeft_apply]
    split_ifs with hg
    · simp only [LinearMap.proj_apply, LinearMap.funLeft_apply]
      congr 1
      funext s
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    · rfl
  have hx : ∀ j, Commute (permX K σ : Module.End K (Tens (Fin q) P M n)) (xJM K EM j) :=
    commute_jucysMurphy_of_commute K EM _ h0 h1
  have hc := commute_casimir_zero EM (permX K σ : Module.End K (Tens (Fin q) P M n)) h0
  refine ⟨?_, fun j => ?_⟩
  · rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, hz.1, map_smul]
  · rw [← Module.End.mul_apply, ← (hx j).eq, Module.End.mul_apply, hz.2 j, map_smul]

