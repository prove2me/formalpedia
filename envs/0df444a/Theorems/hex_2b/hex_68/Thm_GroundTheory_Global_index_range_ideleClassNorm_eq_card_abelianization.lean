-- Prove2me | Theorems.hex_2b.hex_68.Thm_GroundTheory_Global_index_range_ideleClassNorm_eq_card_abelianization
-- name    : GroundTheory.Global.index_range_ideleClassNorm_eq_card_abelianization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:21:47.245679+00:00
-- url     : https://prove2.me/theorems/2b68ed95-56cd-5af7-bd6e-67c5ad82c9ee
-- title:
--   Global: index range idele Class Norm eq card abelianization
-- statement:
--   The Global construction uses the index range idele Class Norm eq card abelianization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L157-L160

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
universe u
variable {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem GroundTheory.Global.index_range_ideleClassNorm_eq_card_abelianization :
    (ideleClassNorm K M).range.index = Nat.card (Abelianization Gal(M/K)) := by sorry
