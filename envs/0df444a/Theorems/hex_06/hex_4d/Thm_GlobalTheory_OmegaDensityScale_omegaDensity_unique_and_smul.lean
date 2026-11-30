-- Prove2me | Theorems.hex_06.hex_4d.Thm_GlobalTheory_OmegaDensityScale_omegaDensity_unique_and_smul
-- name    : GlobalTheory.OmegaDensityScale.omegaDensity_unique_and_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:19:09.191571+00:00
-- url     : https://prove2.me/theorems/064df0b4-c9de-41a6-b54f-13e33e4639b1
-- title:
--   Omega Density Scale: omega Density unique and smul
-- statement:
--   The Omega Density Scale construction uses the omega Density unique and smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmul.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmul.lean#L26-L29

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaLebUnique
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Matrix
open GlobalTheory GlobalTheory.OmegaDensityScale

theorem GlobalTheory.OmegaDensityScale.omegaDensity_unique_and_smul : ∀ (P Q : ℕ) (μ : Measure (UpqT P Q)) (c : ENNReal),
    OmegaDensity μ c → (∀ c', OmegaDensity μ c' → c' = c) ∧
      ∀ a : NNReal, OmegaDensity ((a : ENNReal) • μ) (a * c) := by sorry
