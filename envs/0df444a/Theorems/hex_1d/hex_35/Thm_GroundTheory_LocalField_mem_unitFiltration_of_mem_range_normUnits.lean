-- Prove2me | Theorems.hex_1d.hex_35.Thm_GroundTheory_LocalField_mem_unitFiltration_of_mem_range_normUnits
-- name    : GroundTheory.LocalField.mem_unitFiltration_of_mem_range_normUnits
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:56:09.267047+00:00
-- url     : https://prove2.me/theorems/1d3513c6-c1dc-53e6-b360-7162813c9ed7
-- title:
--   Local Field: mem unit Filtration of mem range norm Units
-- statement:
--   The Local Field construction uses the mem unit Filtration of mem range norm Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Existence.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Existence.lean#L32-L58

import Mathlib
import Definitions.hex_df.hex_cb.Def_GroundTheory_LocalFields_ExistenceDictionary
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hf

theorem GroundTheory.LocalField.mem_unitFiltration_of_mem_range_normUnits {n : ℕ} (hn : 0 < n) (u : 𝒪[K]ˣ) (k : ℤ)
    (h : unitUniformizerPow hπ u k ∈ (normUnits K (lubinTateField Ω hπ hf n)).range) :
    u ∈ unitFiltration K n := by sorry
