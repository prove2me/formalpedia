-- Prove2me | Theorems.hex_23.hex_dc.Thm_Formalism_IndefR_NX_exists_zmod_residue
-- name    : Formalism.IndefR.NX.exists_zmod_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:09:53.866674+00:00
-- url     : https://prove2.me/theorems/23dc21ef-ec0c-5878-bf0a-636021e13ea0
-- title:
--   NX: exists zmod residue
-- statement:
--   The NX construction uses the exists zmod residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L122-L135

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

theorem Formalism.IndefR.NX.exists_zmod_residue (g : ℕ) (hg : g.Prime) (w : HeightOneSpectrum (𝓞 E))
    (hsplit : ({v : HeightOneSpectrum (𝓞 E) | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal}).ncard = Module.finrank ℚ E)
    (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal) (y : 𝓞 E ⧸ w.asIdeal) :
    ∃ x : ZMod g, Ideal.Quotient.mk w.asIdeal ((x.val : ℕ) : 𝓞 E) = y := by sorry
