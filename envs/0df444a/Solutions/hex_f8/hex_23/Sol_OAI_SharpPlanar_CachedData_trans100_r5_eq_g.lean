-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.trans100_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T03:01:41.020492+00:00
-- url     : https://prove2.me/submissions/3485b360-ca5e-4532-9db7-36c2963eaa92

import Mathlib
import Definitions.hex_bb.hex_82.Def_OAIQ098G1392
import Definitions.hex_90.hex_e7.Def_OAIQ098G1597

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers100
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans100_r5_0_eq : ∀ k : Fin 16, trans100Expr 5 0 k = trans100_r5_0 k := by decide +kernel
lemma trans100_r5_1_eq : ∀ k : Fin 16, trans100Expr 5 1 k = trans100_r5_1 k := by decide +kernel
lemma trans100_r5_2_eq : ∀ k : Fin 16, trans100Expr 5 2 k = trans100_r5_2 k := by decide +kernel
lemma trans100_r5_3_eq : ∀ k : Fin 16, trans100Expr 5 3 k = trans100_r5_3 k := by decide +kernel
lemma trans100_r5_4_eq : ∀ k : Fin 16, trans100Expr 5 4 k = trans100_r5_4 k := by decide +kernel
lemma trans100_r5_5_eq : ∀ k : Fin 16, trans100Expr 5 5 k = trans100_r5_5 k := by decide +kernel
lemma trans100_r5_6_eq : ∀ k : Fin 16, trans100Expr 5 6 k = trans100_r5_6 k := by decide +kernel
lemma trans100_r5_7_eq : ∀ k : Fin 16, trans100Expr 5 7 k = trans100_r5_7 k := by decide +kernel
lemma trans100_r5_8_eq : ∀ k : Fin 16, trans100Expr 5 8 k = trans100_r5_8 k := by decide +kernel
lemma trans100_r5_9_eq : ∀ k : Fin 16, trans100Expr 5 9 k = trans100_r5_9 k := by decide +kernel
lemma trans100_r5_10_eq : ∀ k : Fin 16, trans100Expr 5 10 k = trans100_r5_10 k := by decide +kernel
lemma trans100_r5_11_eq : ∀ k : Fin 16, trans100Expr 5 11 k = trans100_r5_11 k := by decide +kernel
lemma trans100_r5_12_eq : ∀ k : Fin 16, trans100Expr 5 12 k = trans100_r5_12 k := by decide +kernel
lemma trans100_r5_13_eq : ∀ k : Fin 16, trans100Expr 5 13 k = trans100_r5_13 k := by decide +kernel
lemma trans100_r5_14_eq : ∀ k : Fin 16, trans100Expr 5 14 k = trans100_r5_14 k := by decide +kernel
lemma trans100_r5_15_eq : ∀ k : Fin 16, trans100Expr 5 15 k = trans100_r5_15 k := by decide +kernel
lemma trans100_r5_eq_g_oai (i k : Fin 16) : trans100Expr 5 i k = trans100_r5 i k := by
  fin_cases i
  · exact trans100_r5_0_eq k
  · exact trans100_r5_1_eq k
  · exact trans100_r5_2_eq k
  · exact trans100_r5_3_eq k
  · exact trans100_r5_4_eq k
  · exact trans100_r5_5_eq k
  · exact trans100_r5_6_eq k
  · exact trans100_r5_7_eq k
  · exact trans100_r5_8_eq k
  · exact trans100_r5_9_eq k
  · exact trans100_r5_10_eq k
  · exact trans100_r5_11_eq k
  · exact trans100_r5_12_eq k
  · exact trans100_r5_13_eq k
  · exact trans100_r5_14_eq k
  · exact trans100_r5_15_eq k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.trans100_r5_eq_g_oai := @OAI.SharpPlanar.CachedData.trans100_r5_eq_g_oai
