-- Prove2me | Theorems.hex_16.hex_49.Thm_Formalism_L2_Fam_DivCQ_unrAt_mul
-- name    : Formalism.L2.Fam.DivCQ.unrAt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:07.40255+00:00
-- url     : https://prove2.me/theorems/16494b26-e989-528a-930f-51ee1f562a74
-- title:
--   Div CQ: unr At mul
-- statement:
--   The Div CQ construction uses the unr At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L44-L47

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.unrAt_mul {L : Type} [Field L] [NumberField L] {χ ψ : HChar L} {w : HeightOneSpectrum (𝓞 L)}
    (hχ : χ.UnrAt w) (hψ : ψ.UnrAt w) : (χ * ψ).UnrAt w := by sorry
