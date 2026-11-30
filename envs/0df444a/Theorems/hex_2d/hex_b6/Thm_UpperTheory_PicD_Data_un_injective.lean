-- Prove2me | Theorems.hex_2d.hex_b6.Thm_UpperTheory_PicD_Data_un_injective
-- name    : UpperTheory.PicD.Data.un_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:15:22.543224+00:00
-- url     : https://prove2.me/theorems/2db6a0a5-5989-4ece-a9fe-a0e2e72154de
-- title:
--   Data: un injective
-- statement:
--   The Data construction uses the un injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L86-L87

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
open UpperTheory UpperTheory.PicD
open UpperTheory.PicD.Data
variable (P : Data)

theorem UpperTheory.PicD.Data.un_injective {R : Type} [CommRing R] : Function.Injective (P.un (R := R)) := by sorry
