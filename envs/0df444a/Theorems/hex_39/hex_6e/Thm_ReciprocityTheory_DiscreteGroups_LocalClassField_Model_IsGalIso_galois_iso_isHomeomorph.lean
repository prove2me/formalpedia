-- Prove2me | Theorems.hex_39.hex_6e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_IsGalIso_galois_iso_isHomeomorph
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.galois_iso_isHomeomorph
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:26:14.136136+00:00
-- url     : https://prove2.me/theorems/396edf0d-5d69-5371-8326-71f26b2ab728
-- title:
--   Is Gal Iso: galois iso is Homeomorph
-- statement:
--   The Is Gal Iso construction uses the galois iso is Homeomorph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L102-L112

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.galois_iso_isHomeomorph {φ} (hφ : m.IsGalIso φ) : IsHomeomorph φ := by sorry
