-- Prove2me | Theorems.hex_24.hex_78.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm_eq_one
-- name    : GroundTheory.Global.CyclotomicSymbol.ideleSymbol_ideleNorm_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:12:26.236512+00:00
-- url     : https://prove2.me/theorems/247837bd-edbc-569b-9a57-bd720081050c
-- title:
--   Cyclotomic Symbol: idele Symbol idele Norm eq one
-- statement:
--   The Cyclotomic Symbol construction uses the idele Symbol idele Norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L173-L177

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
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
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)

theorem GroundTheory.Global.CyclotomicSymbol.ideleSymbol_ideleNorm_eq_one (F : FiniteSubfield) [IsGalois ℚ F.1]
    [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)] {x : IdeleGroup K.1}
    (h : ideleSymbol K.1 (compositum K F).1 x = 1) : ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x) = 1 := by sorry
