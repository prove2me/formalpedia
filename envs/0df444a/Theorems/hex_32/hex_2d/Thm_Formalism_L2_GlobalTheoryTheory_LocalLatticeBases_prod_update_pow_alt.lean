-- Prove2me | Theorems.hex_32.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_prod_update_pow_alt
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.prod_update_pow_alt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:45:01.303152+00:00
-- url     : https://prove2.me/theorems/322d5ee7-997b-570d-b144-e7e46a2e978a
-- title:
--   Local Lattice Bases: prod update pow alt
-- statement:
--   The Local Lattice Bases construction uses the prod update pow alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L667-L674
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L667-L674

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.prod_update_pow_alt {R : Type} [CommRing R] (j : Fin r) (p : R) (μ : Fin r → ℕ) :
    ∏ a, (Function.update (1 : Fin r → R) j p) a ^ μ a = p ^ μ j := by sorry
