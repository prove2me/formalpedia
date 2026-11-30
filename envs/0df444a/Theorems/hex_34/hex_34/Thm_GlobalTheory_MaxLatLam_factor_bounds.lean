-- Prove2me | Theorems.hex_34.hex_34.Thm_GlobalTheory_MaxLatLam_factor_bounds
-- name    : GlobalTheory.MaxLatLam.factor_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:10:03.932899+00:00
-- url     : https://prove2.me/theorems/3434096d-1edd-46e9-8196-df30d8620858
-- title:
--   Max Lat Lam: factor bounds
-- statement:
--   The Max Lat Lam construction uses the factor bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MaximalLatticeLocalFactorProductPosAndLe.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MaximalLatticeLocalFactorProductPosAndLe.lean#L12-L23

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Definitions.hex_fb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalLatticeLocalFactorProductPosAndLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MaxLatLam

theorem GlobalTheory.MaxLatLam.factor_bounds {q : ℝ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    0 < (q ^ n - (-1) ^ n) / (q + 1) ∧ (q ^ n - (-1) ^ n) / (q + 1) ≤ (q ^ 2) ^ ((n : ℝ) / 2) := by sorry
