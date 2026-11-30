-- Prove2me | Theorems.hex_17.hex_9d.Thm_GroundTheory_LocalField_of_localReciprocityAbelian_symm
-- name    : GroundTheory.LocalField.of_localReciprocityAbelian_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:02.819149+00:00
-- url     : https://prove2.me/theorems/179d6834-22e5-594e-b7b3-81478ae02e9b
-- title:
--   Local Field: of local Reciprocity Abelian symm
-- statement:
--   The Local Field construction uses the of local Reciprocity Abelian symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L308-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L308-L311

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.LocalField.of_localReciprocityAbelian_symm (x : Kˣ ⧸ (normUnits K L).range) :
    Abelianization.of ((localReciprocityAbelian L).symm x) = (localReciprocity L).symm x := by sorry
