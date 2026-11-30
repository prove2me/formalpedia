-- Prove2me | solution 1 for PI.SRW.first_dual_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:52.487123+00:00
-- url     : https://prove2.me/submissions/cb66656d-28be-4cea-a844-2818580a787d

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Theorems.hex_d9.hex_d7.Thm_PI_SRW_pair_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution : DualEStep := by
  intro E _ _ _ S r T aa F0 Λ hC b x hx
  obtain ⟨_, hU, _, _, hX, hne, hst, _⟩ := hC
  rw [FractionalIdeal.mem_inv_iff (hne b)]
  intro t ht
  have h1 : star t • F0.e b ∈ Formalism.L2.SG.Saturated.latSpan aa F0.e :=
    Submodule.subset_span ⟨b, star t, hst b t ht, rfl⟩
  have h2 : star t • F0.e b ∈ XLam Λ (⟨F0, F0.z⟩ : LFlag S r T) := hX ▸ h1
  have hmem : star t • F0.e b ∈ Λ := (Submodule.mem_inf.1 h2).1
  obtain ⟨o, ho⟩ := pair_int S hU hx hmem
  rw [FractionalIdeal.mem_one_iff]
  refine ⟨o, ?_⟩
  rw [ho, LinearMap.map_smulₛₗ₂, starRingEnd_apply, star_star, smul_eq_mul, mul_comm]
end PI.SRW
