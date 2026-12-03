-- Prove2me | Theorems.hex_22.hex_84.Thm_GroundTheory_LocalField_range_normUnits_sup_le
-- name    : GroundTheory.LocalField.range_normUnits_sup_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:55:55.766563+00:00
-- url     : https://prove2.me/theorems/2284f7fb-e52d-5849-b362-b2522734fcca
-- title:
--   Local Field: range norm Units sup le
-- statement:
--   The Local Field construction uses the range norm Units sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Existence.lean#L77-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Existence.lean#L77-L107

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

theorem GroundTheory.LocalField.range_normUnits_sup_le {n m : ℕ} (hn : 0 < n) {E : IntermediateField K Ω}
    (hE : IsUnramifiedSubextension E) (hmE : m ∣ Module.finrank K E) {H : Subgroup Kˣ}
    (hnH : unitFiltrationUnits K n ≤ H) (hmH : (powMonoidHom m : Kˣ →* Kˣ).range ≤ H) :
    (normUnits K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)).range ≤ H := by sorry
