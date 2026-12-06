-- Prove2me | solution 2 for P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_abelian_nat__5ff9c40c8439
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:51.752601+00:00
-- url     : https://prove2.me/submissions/39c03de8-e904-41ab-b71b-1185f50c413a

import Mathlib
import Definitions.hex_a8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupAbelianNat
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_98.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupAbelianNatStatement
import Theorems.hex_2e.hex_09.Thm_GlobalTheory_PMon_Ram_pow_mem_upperRamificationGroup_abelian_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (M : IntermediateField F (SeparableClosure F)) [FiniteDimensional F ↥M] [IsAbelianGalois F ↥M] (p e n : ℕ), OrdIs F p e → ∀ σ ∈ upperRamificationGroup F ↥M (n : ℝ), σ ^ p ∈ upperRamificationGroup F ↥M ((min (2 * n) (n + e) : ℕ) : ℝ) := by
  first | exact @GlobalTheory.PMon.Ram.pow_mem_upperRamificationGroup_abelian_nat | exact GlobalTheory.PMon.Ram.pow_mem_upperRamificationGroup_abelian_nat | (intros; apply GlobalTheory.PMon.Ram.pow_mem_upperRamificationGroup_abelian_nat <;> assumption)
end _root_.GlobalTheory.T
