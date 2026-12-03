-- Prove2me | Theorems.hex_22.hex_db.Thm_GroundTheory_LocalField_setIntegral_units_eq_sum
-- name    : GroundTheory.LocalField.setIntegral_units_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:57:34.534731+00:00
-- url     : https://prove2.me/theorems/22dbe98b-614d-4f26-84f0-0f91a8af9699
-- title:
--   Local Field: set Integral units eq sum
-- statement:
--   The Local Field construction uses the set Integral units eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaGauss.lean#L84-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaGauss.lean#L84-L117

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]

theorem GroundTheory.LocalField.setIntegral_units_eq_sum {c : ℕ} (G : Kˣ → ℂ)
    (hG : ∀ x ∈ unitFiltrationUnits K 0, ∀ w ∈ unitFiltrationUnits K c, G (x * w) = G x) :
    ∫ u in (unitFiltrationUnits K 0 : Set Kˣ), G u ∂multHaar K =
      ((multHaar K (unitFiltrationUnits K c)).toReal : ℂ) *
        ∑ t : unitsModFiltration K c, G (unitsModRep t) := by sorry
