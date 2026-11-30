-- Prove2me | Theorems.hex_1c.hex_4b.Thm_Formalism_IndefR_NX_imaginary_generator_mul_denominator
-- name    : Formalism.IndefR.NX.imaginary_generator_mul_denominator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:42:11.480569+00:00
-- url     : https://prove2.me/theorems/1c4bbb26-974a-5c12-bdf9-3e3a106248b1
-- title:
--   NX: imaginary generator mul denominator
-- statement:
--   The NX construction uses the imaginary generator mul denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L164-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L164-L171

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
variable (D : D7)

theorem Formalism.IndefR.NX.imaginary_generator_mul_denominator : D.host.xi0 * ((xiDen D : 𝓞 D.host.E) : D.host.E) = -1 := by sorry
