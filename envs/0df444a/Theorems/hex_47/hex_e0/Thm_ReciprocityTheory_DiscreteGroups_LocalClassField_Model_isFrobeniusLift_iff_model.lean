-- Prove2me | Theorems.hex_47.hex_e0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_isFrobeniusLift_iff_model
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isFrobeniusLift_iff_model
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:27:21.972309+00:00
-- url     : https://prove2.me/theorems/47e0df17-0a6d-53fa-9cd1-ffe63c1ab839
-- title:
--   Model: is Frobenius Lift iff model
-- statement:
--   The Model construction uses the is Frobenius Lift iff model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBB.lean#L114-L124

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isFrobeniusLift_iff_model [IsNonarchimedeanLocalField K] {φ} (hφ : m.IsGalIso φ)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : IsFrobeniusLift K g ↔ IsFrob p m.K' (φ g) := by sorry
