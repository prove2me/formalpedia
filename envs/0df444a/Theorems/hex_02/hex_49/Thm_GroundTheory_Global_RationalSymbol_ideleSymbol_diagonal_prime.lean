-- Prove2me | Theorems.hex_02.hex_49.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_prime
-- name    : GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:38:36.876241+00:00
-- url     : https://prove2.me/theorems/02494f4c-365b-5205-80f8-07445f6d1a98
-- title:
--   Rational Symbol: idele Symbol diagonal prime
-- statement:
--   The Rational Symbol construction uses the idele Symbol diagonal prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L175-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L175-L200

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
variable {L}
variable (L)

theorem GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_prime (v₀ v' : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} {ζ : L}
    (hζ : ζ ^ (prime v₀ ^ n) = 1) : ideleSymbol ℚ L (diagonal ℚ (primeRat v')) ζ = ζ := by sorry
