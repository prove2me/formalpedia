-- Prove2me | Theorems.hex_11.hex_43.Thm_GlobalTheory_OmegaDensityScale_omegaDensity_smul
-- name    : GlobalTheory.OmegaDensityScale.omegaDensity_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:07:30.356087+00:00
-- url     : https://prove2.me/theorems/1143aff4-c35b-5192-bb4e-be232b716635
-- title:
--   Omega Density Scale: omega Density smul
-- statement:
--   The Omega Density Scale construction uses the omega Density smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmul.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDensityUpqUniqueAndSmul.lean#L18-L24

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaLebUnique
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_CompactDualUnique_omegaDensity_smul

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

theorem GlobalTheory.OmegaDensityScale.omegaDensity_smul {P Q : ℕ} {μ : Measure (UpqT P Q)} {c : ENNReal}
    (h : OmegaDensity μ c) (a : NNReal) : OmegaDensity ((a : ENNReal) • μ) (a * c) := by sorry
