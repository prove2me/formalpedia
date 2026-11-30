-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.mem_iff_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:59.407181+00:00
-- url     : https://prove2.me/submissions/f5e11f83-8c28-4225-a8bb-3313b907879d

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_35.hex_ed.Thm_GlobalTheory_AdelicU_SelfDual_eq_sum_col
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (h1 : S * Φ = 1) (hS : ∀ j, (fun i => S i j) ∈ L)
    (hΦ : ∀ x ∈ L, ∀ j, (Φ *ᵥ x) j ∈ (algebraMap (𝓞 E) E).range) (y : Fin n → E) :
    y ∈ L ↔ ∀ j, (Φ *ᵥ y) j ∈ (algebraMap (𝓞 E) E).range := by
  refine ⟨hΦ y, fun h => ?_⟩
  rw [eq_sum_col h1 y]
  refine sum_mem fun j _ => ?_
  obtain ⟨r, hr⟩ := h j
  rw [← hr]
  exact L.smul_mem r (hS j)
end GlobalTheory.AdelicU.SelfDual
