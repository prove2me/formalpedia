-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_support_row_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:08.415386+00:00
-- url     : https://prove2.me/submissions/56331497-f940-4bac-9854-2e5c24602d1e

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Theorems.hex_0f.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_support_row_weight_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (R : Type) [CommRing R] {r n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν) (d : Fin r × Fin n →₀ ℕ)
    (hd : coeff d f ≠ 0) : ∀ a, Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) d a ≤ ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a := by
  intro a
  rw [← weyl_support_row_weight_sum R hn ν hν f hf d hd]
  exact Finset.single_le_sum (f := fun a => Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) d a)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
