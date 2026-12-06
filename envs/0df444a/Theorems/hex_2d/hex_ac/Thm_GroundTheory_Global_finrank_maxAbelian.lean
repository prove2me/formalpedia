-- Prove2me | Theorems.hex_2d.hex_ac.Thm_GroundTheory_Global_finrank_maxAbelian
-- name    : GroundTheory.Global.finrank_maxAbelian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:13.437586+00:00
-- url     : https://prove2.me/theorems/2dacdc6c-b069-5b8b-a7bc-3a2756ecc17e
-- title:
--   Global: finrank max Abelian
-- statement:
--   The Global construction uses the finrank max Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L35-L42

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
variable (K M : Type*) [Field K] [Field M] [Algebra K M]
variable [FiniteDimensional K M] [IsGalois K M]

theorem GroundTheory.Global.finrank_maxAbelian :
    Module.finrank K (maxAbelian K M) = Nat.card (Abelianization Gal(M/K)) := by sorry
