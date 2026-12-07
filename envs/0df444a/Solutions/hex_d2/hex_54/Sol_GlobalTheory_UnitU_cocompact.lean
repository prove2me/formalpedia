-- Prove2me | solution 1 for GlobalTheory.UnitU.cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:18:24.333953+00:00
-- url     : https://prove2.me/submissions/70811258-53fa-4528-939b-3c049323ed6e

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Theorems.hex_01.hex_9e.Thm_GlobalTheory_UnitU_mem_UX_iff
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_UnitU_isClosedEmbedding_val
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_UnitU_reduce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
namespace GlobalTheory.UnitU
theorem _root_.solution (D : D7) (ρ : ℕ) :
    ∃ K : Set (UX D ρ), IsCompact K ∧ ∀ u : UX D ρ, ∃ γ ∈ UXQ D ρ, ∃ k ∈ K, u = γ * k := by
  obtain ⟨C, hC, hred⟩ := reduce D ρ
  let C' : Set (AE D) := insert 0 (insert 1 C)
  have hC' : IsCompact C' := (hC.insert 1).insert 0
  let P : Set (Matrix (Fin ρ) (Fin ρ) (AE D)) := Set.univ.pi fun _ => Set.univ.pi fun _ => C'
  have hP : IsCompact P := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC'
  refine ⟨(fun u : UX D ρ => u.1.1) ⁻¹' P, (isClosedEmbedding_val D ρ).isCompact_preimage hP, fun u => ?_⟩
  obtain ⟨γ, hγ, hγu⟩ := hred u
  refine ⟨γ, hγ, γ⁻¹ * u, ?_, (mul_inv_cancel_left γ u).symm⟩
  have hk := (mem_UX_iff (γ⁻¹ * u).1).1 (γ⁻¹ * u).2
  intro i _ j _
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inr (Or.inr (hγu i j h))
  · exact Or.inr (Or.inl (hk i i).2)
  · exact Or.inl ((hk i j).1 h)
end GlobalTheory.UnitU
