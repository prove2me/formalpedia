-- Prove2me | Theorems.hex_11.hex_2d.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_eq_one
-- name    : GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:47:56.760591+00:00
-- url     : https://prove2.me/theorems/112ddfe4-352e-44a4-a1f2-099e7f719040
-- title:
--   Rational Symbol: idele Symbol diagonal eq one
-- statement:
--   The Rational Symbol construction uses the idele Symbol diagonal eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L291-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L291-L295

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

theorem GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_eq_one (S : Set ℕ) [IsCyclotomicExtension S ℚ L] (a : ℚˣ) :
    ideleSymbol ℚ L (diagonal ℚ a) = 1 := by sorry
