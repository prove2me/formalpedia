-- Prove2me | Theorems.hex_40.hex_fd.Thm_GroundTheory_Global_IdeleClassLimit_mem_layerGroup
-- name    : GroundTheory.Global.IdeleClassLimit.mem_layerGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:36.203688+00:00
-- url     : https://prove2.me/theorems/40fdd4b3-1aac-543f-8433-d90d3a4b5e9e
-- title:
--   Idele Class Limit: mem layer Group
-- statement:
--   The Idele Class Limit construction uses the mem layer Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L42-L44

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger

theorem GroundTheory.Global.IdeleClassLimit.mem_layerGroup {L : FiniteSubfield} {m : ℕ+} {τ : Gal(ℚ̄/ℚ)} :
    τ ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) ↔ τ ∈ L.1.fixingSubgroup ∧ τ ∈ degreeLevel m := by sorry
