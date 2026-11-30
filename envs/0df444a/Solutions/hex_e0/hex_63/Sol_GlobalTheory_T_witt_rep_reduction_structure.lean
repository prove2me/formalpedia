-- Prove2me | solution 1 for GlobalTheory.T.witt_rep_reduction_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:24.476167+00:00
-- url     : https://prove2.me/submissions/31105029-10d7-4d56-b3e0-36efb9643d2d

import Mathlib
import Definitions.hex_a6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructure
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_5f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructureStatement
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_DetInv_special_fibre_generators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Free ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (h d N : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ) (s : ℤ_[p] →+* WittVector p k) (ρ : Λ →+* Matrix (Fin h) (Fin h) (WittVector p k)), (∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = s c • (1 : Matrix (Fin h) (Fin h) (WittVector p k))) → (∀ a : Λ, (ρ a).charpoly = ((LinearMap.mulLeft ℤ_[p] a).charpoly ^ N).map s) → ∃ x : Fin N → Fin h → k, Submodule.span k (Set.range fun ij : Fin N × Fin d => (ρ (b ij.2)).map WittVector.constantCoeff *ᵥ x ij.1) = ⊤ := by
  first | exact @GlobalTheory.DetInv.special_fibre_generators | exact GlobalTheory.DetInv.special_fibre_generators | (intros; apply GlobalTheory.DetInv.special_fibre_generators <;> assumption)
end _root_.GlobalTheory.T
