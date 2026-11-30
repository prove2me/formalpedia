-- Prove2me | Theorems.hex_28.hex_1b.Thm_Formalism_IndefR_NX_primesOver_eq_places
-- name    : Formalism.IndefR.NX.primesOver_eq_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:10:24.374064+00:00
-- url     : https://prove2.me/theorems/281bc815-365a-5666-bae8-89d3d018f4ea
-- title:
--   NX: primes Over eq places
-- statement:
--   The NX construction uses the primes Over eq places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L29-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L29-L60

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.IndefR.NX.primesOver_eq_places (g : ℕ) [Fact g.Prime] :
    (Ideal.span {(g : ℤ)}).primesOver (𝓞 E) =
      (fun v : HeightOneSpectrum (𝓞 E) => v.asIdeal) '' {v | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal} := by sorry
