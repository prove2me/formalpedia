-- Prove2me | solution 1 for Formalism.L2.Ker.sum_reps_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:50:38.044136+00:00
-- url     : https://prove2.me/submissions/dbe2a99d-5124-49dc-89d7-98ba96cb6970

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_7f.hex_71.Thm_Formalism_L2_Ker_sum_reps_eq
import Theorems.hex_57.hex_b7.Thm_Formalism_L2_Th1_H_reps_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) (g : V → ℂ)
    (hg : ∀ x ∈ Λ₂, ∀ m ∈ Λ₂, m ∈ Λ₁ → g (x + m) = g x) {x₀ : V} (hx₀ : x₀ ∈ Λ₂) :
    ∑ x ∈ S, g (x₀ + x) = ∑ x ∈ S, g x := by
  classical
  rw [← sum_reps_eq (reps_translate hS hx₀) hS g hg, Finset.sum_image]
  intro a _ b _ h
  exact add_left_cancel h
end Formalism.L2.Ker
