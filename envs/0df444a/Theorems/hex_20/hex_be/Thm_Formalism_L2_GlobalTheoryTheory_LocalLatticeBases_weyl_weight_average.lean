-- Prove2me | Theorems.hex_20.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_weight_average
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_weight_average
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:45:02.684827+00:00
-- url     : https://prove2.me/theorems/20bee7a5-4dc1-5a83-aeac-1212813cffe6
-- title:
--   Local Lattice Bases: weyl weight average
-- statement:
--   The Local Lattice Bases construction uses the weyl weight average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L458-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L458-L489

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_weight_average (hν : Antitone ν) {ι : Type} [Fintype ι] (μ : ι → Fin r → ℕ)
    (hs : ∀ i, ∑ a, μ i a = ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a)
    (hc : ∀ m, (Finset.univ.filter fun i => μ i = m).card = Module.finrank ℤ (t2wPc hn ν m)) (j : Fin r) :
    r * ∑ i, μ i j = Fintype.card ι * ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a := by sorry
