-- Prove2me | Theorems.hex_37.hex_73.Thm_UpperTheory_V_Two_modulus_adjoinISqrtNegPrimes
-- name    : UpperTheory.V.Two.modulus_adjoinISqrtNegPrimes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:26:02.803701+00:00
-- url     : https://prove2.me/theorems/3773efc3-6271-5b72-9d5a-efe6a71a88e8
-- title:
--   Two: modulus adjoin ISqrt Neg Primes
-- statement:
--   The Two construction uses the modulus adjoin ISqrt Neg Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L30-L32

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
open UpperTheory UpperTheory.V
open UpperTheory.V.Two

theorem UpperTheory.V.Two.modulus_adjoinISqrtNegPrimes (M : AbF) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) : (base2 M q d).m = M.m * 4 * q * d := by sorry
