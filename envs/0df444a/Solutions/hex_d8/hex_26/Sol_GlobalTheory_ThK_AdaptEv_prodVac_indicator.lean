-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.prodVac_indicator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:24:55.529579+00:00
-- url     : https://prove2.me/submissions/2d2dc18d-1125-4543-90b8-4c10c7cf534e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem solution {κ ι κ₁ R : Type} (eq : κ ≃ ι ⊕ κ₁) (S : Set R) :
    prodVac eq (Set.indicator {x : ι → R | ∀ i, x i ∈ S} 1) (Set.indicator {x : κ₁ → R | ∀ i, x i ∈ S} 1) =
      Set.indicator {x : κ → R | ∀ k, x k ∈ S} 1 := by
  ext x
  simp only [prodVac, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  have hiff : (∀ k, x k ∈ S) ↔ (∀ i, x (eq.symm (Sum.inl i)) ∈ S) ∧ (∀ j, x (eq.symm (Sum.inr j)) ∈ S) := by
    constructor
    · intro h; exact ⟨fun i => h _, fun j => h _⟩
    · rintro ⟨h1, h2⟩ k
      have hk : k = eq.symm (eq k) := (eq.symm_apply_apply k).symm
      rw [hk]; rcases eq k with i | j
      · exact h1 i
      · exact h2 j
  by_cases h1 : ∀ i, x (eq.symm (Sum.inl i)) ∈ S <;>
    by_cases h2 : ∀ j, x (eq.symm (Sum.inr j)) ∈ S <;>
    simp [hiff, h1, h2]
