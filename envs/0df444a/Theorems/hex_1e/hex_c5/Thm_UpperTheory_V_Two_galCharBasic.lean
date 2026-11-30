-- Prove2me | Theorems.hex_1e.hex_c5.Thm_UpperTheory_V_Two_galCharBasic
-- name    : UpperTheory.V.Two.galCharBasic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:34:03.164895+00:00
-- url     : https://prove2.me/theorems/1ec535f0-c062-5500-a0d1-0e4c332e97e3
-- title:
--   Two: gal Char Basic
-- statement:
--   The Two construction uses the gal Char Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/GalCharBasic.lean#L22-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/GalCharBasic.lean#L22-L76

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bf.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GalCharBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise

theorem UpperTheory.V.Two.galCharBasic :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (m : ℕ) [NeZero m], Function.Surjective (galChar Ω m) ∧ IsOpen ((galChar Ω m).ker : Set (G ℚ Ω)) ∧
      (∀ (g : G ℚ Ω) (a : ℕ) (ζ : Ω), IsPrimitiveRoot ζ m → g ζ = ζ ^ a → (galChar Ω m g : ZMod m) = a) ∧
      ∀ (n : ℕ) [NeZero n] (h : m ∣ n) (g : G ℚ Ω), ZMod.unitsMap h (galChar Ω n g) = galChar Ω m g := by sorry
