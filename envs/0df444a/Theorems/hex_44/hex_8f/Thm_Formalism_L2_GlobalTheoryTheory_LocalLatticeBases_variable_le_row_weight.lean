-- Prove2me | Theorems.hex_44.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_variable_le_row_weight
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.variable_le_row_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:44:58.618971+00:00
-- url     : https://prove2.me/theorems/448fe583-468c-5db6-97cc-4eb91c7b5840
-- title:
--   Local Lattice Bases: variable le row weight
-- statement:
--   The Local Lattice Bases construction uses the variable le row weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L144-L153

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
variable (R : Type) [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.variable_le_row_weight (d : Fin r × Fin n →₀ ℕ) (v : Fin r × Fin n) :
    d v ≤ Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) d v.1 := by sorry
