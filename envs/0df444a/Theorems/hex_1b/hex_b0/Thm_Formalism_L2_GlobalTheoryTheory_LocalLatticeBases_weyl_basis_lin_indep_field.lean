-- Prove2me | Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_basis_lin_indep_field
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_basis_lin_indep_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:45:02.468791+00:00
-- url     : https://prove2.me/theorems/1bb091dc-47ba-5c69-9885-b1d7e2b10b6d
-- title:
--   Local Lattice Bases: weyl basis lin indep field
-- statement:
--   The Local Lattice Bases construction uses the weyl basis lin indep field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L620-L650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L620-L650

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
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
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_basis_lin_indep_field (hν : Antitone ν) (K : Type) [Field K] [CharZero K] {ι : Type}
    (b : Module.Basis ι ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν)) :
    LinearIndependent K (fun i => MvPolynomial.map (Int.castRingHom K)
      ((b i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ)) := by sorry
