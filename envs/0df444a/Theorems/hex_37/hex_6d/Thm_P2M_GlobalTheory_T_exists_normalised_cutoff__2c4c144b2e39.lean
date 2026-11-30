-- Prove2me | Theorems.hex_37.hex_6d.Thm_P2M_GlobalTheory_T_exists_normalised_cutoff__2c4c144b2e39
-- name    : P2M_GlobalTheory_T_exists_normalised_cutoff__2c4c144b2e39
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:11:01.170055+00:00
-- url     : https://prove2.me/theorems/376d441b-007f-5d92-bdb7-e8e6cd2a674c
-- title:
--   P2 M Global Theory T exists normalised cutoff  2c4c144b2e39: P2 M Global Theory T exists normalised cutoff  2c4c144b2e39
-- statement:
--   The P2 M Global Theory T exists normalised cutoff  2c4c144b2e39 construction uses the P2 M Global Theory T exists normalised cutoff  2c4c144b2e39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedCutoffStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedCutoffStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoff
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_normalised_cutoff__2c4c144b2e39 : ∀ (m : ℕ) (G S : Set (Matrix (Fin m) (Fin m) ℂ)) (μS : Measure (PI.MtM m)), PI.IsMatGroup G → PI.IsMatGroup S → S ⊆ G → PI.IsHaarOnM S μS → PI.IsRightInvM S μS → ∃ φ : PI.MtM m → ℝ≥0∞, Measurable φ ∧ ∀ x : PI.MtM m, Matrix.of x ∈ G → ∫⁻ s, φ (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS = 1 := by sorry

alias «GlobalTheory».«T».«exists_normalised_cutoff'» := P2M_GlobalTheory_T_exists_normalised_cutoff__2c4c144b2e39
