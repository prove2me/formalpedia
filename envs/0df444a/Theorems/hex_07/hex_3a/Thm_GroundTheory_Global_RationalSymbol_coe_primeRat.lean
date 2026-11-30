-- Prove2me | Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
-- name    : GroundTheory.Global.RationalSymbol.coe_primeRat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:43.683575+00:00
-- url     : https://prove2.me/theorems/073a1825-1d6e-5f33-b57d-03c5299975e1
-- title:
--   Rational Symbol: coe prime Rat
-- statement:
--   The Rational Symbol construction uses the coe prime Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L114-L115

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

theorem GroundTheory.Global.RationalSymbol.coe_primeRat (v : HeightOneSpectrum (𝓞 ℚ)) : ((primeRat v : ℚˣ) : ℚ) = (prime v : ℚ) := by sorry

attribute [defeq] GroundTheory.Global.RationalSymbol.coe_primeRat
