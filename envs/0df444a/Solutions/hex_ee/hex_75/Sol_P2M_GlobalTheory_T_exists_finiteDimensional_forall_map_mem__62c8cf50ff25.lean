-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_finiteDimensional_forall_map_mem__62c8cf50ff25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:18:16.587807+00:00
-- url     : https://prove2.me/submissions/8a039e7b-7e1a-4be8-ba2f-a26fd1b9ea17

import Mathlib
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMem
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Theorems.hex_12.hex_27.Thm_GlobalTheory_KHomFinite_exists_finiteDimensional_forall_map_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (M : GKMod p q), AdmGK M → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V), IsKLieAct act → ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → KStable act W → (∀ v ∈ W, v ∈ ⨆ μ : Ix p q → ℚ, wtSub act μ) → ∃ E : Submodule ℂ M.V, FiniteDimensional ℂ E ∧ ∀ φ : V →ₗ[ℂ] M.V, (∀ Z, IsKC Z → ∀ v, φ (act Z v) = M.act Z (φ v)) → ∀ v ∈ W, φ v ∈ E := by
  first | exact @GlobalTheory.KHomFinite.exists_finiteDimensional_forall_map_mem | exact GlobalTheory.KHomFinite.exists_finiteDimensional_forall_map_mem | (intros; apply GlobalTheory.KHomFinite.exists_finiteDimensional_forall_map_mem <;> assumption)
end _root_.GlobalTheory.T
