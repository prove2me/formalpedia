-- Prove2me | Theorems.hex_3c.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_GR_exists_addChar_ne_one
-- name    : GlobalTheory.CompanionTheory.Ar.GR.exists_addChar_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:46.655848+00:00
-- url     : https://prove2.me/theorems/3c29fbd9-a807-5a8e-96fb-aa60ccdba385
-- title:
--   GR: exists add Char ne one
-- statement:
--   The GR construction uses the exists add Char ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSplitIdempotentConjugation.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSplitIdempotentConjugation.lean#L16-L37

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_48.hex_40.Def_ReciprocityTheory_DualLattices_ImportsAlt
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_be.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGeneratesStatement
import Definitions.hex_04.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmullerStatement
import Definitions.hex_fa.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowersStatement
import Definitions.hex_6d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualHopfOrderGaussSumStatement
import Definitions.hex_e0.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraFurther
import Definitions.hex_b7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSplitIdempotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.exists_addChar_ne_one (C F : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field F]
    [Finite F] : ∃ ψ : AddChar F C, ψ ≠ 1 := by sorry
