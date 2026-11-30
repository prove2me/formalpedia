-- Prove2me | Theorems.hex_28.hex_79.Thm_GlobalTheory_HostZeroFree_even_quadratic_two_pow
-- name    : GlobalTheory.HostZeroFree.even_quadratic_two_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:05:26.858317+00:00
-- url     : https://prove2.me/theorems/287909ae-2fab-5fd2-ad17-15a858d04a4f
-- title:
--   Host Zero Free: even quadratic two pow
-- statement:
--   The Host Zero Free construction uses the even quadratic two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L26-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoprimeFourMulTwoPow.lean#L26-L84

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree

theorem GlobalTheory.HostZeroFree.even_quadratic_two_pow (e : ℕ) (ξ : DirichletCharacter ℂ (4 * 2 ^ e)) (hev : ξ.Even)
    (h2 : ξ ^ 2 = 1) :
    (∀ a : ℕ, Odd a → ξ (a : ZMod (4 * 2 ^ e)) = 1) ∨
    (∀ a : ℕ, Odd a → ξ (a : ZMod (4 * 2 ^ e)) = ((ZMod.χ₈ (a : ZMod 8) : ℤ) : ℂ)) := by sorry
