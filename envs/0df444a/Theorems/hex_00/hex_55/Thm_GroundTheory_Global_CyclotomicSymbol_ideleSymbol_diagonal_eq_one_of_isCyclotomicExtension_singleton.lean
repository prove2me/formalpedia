-- Prove2me | Theorems.hex_00.hex_55.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one_of_isCyclotomicExtension_singleton
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_isCyclotomicExtension_singleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:15.566406+00:00
-- url     : https://prove2.me/theorems/00554031-d5c1-59f1-a516-c7bf832f0fec
-- title:
--   Cyclotomic Symbol: idele Symbol diagonal eq one of is Cyclotomic Extension singleton
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol diagonal eq one of is Cyclotomic Extension singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicBase.lean#L43-L45

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_isCyclotomicExtension_singleton (m : ℕ)
    [IsCyclotomicExtension {m} K L] (a : Kˣ) : ideleSymbol K L (diagonal K a) = 1 := by sorry
