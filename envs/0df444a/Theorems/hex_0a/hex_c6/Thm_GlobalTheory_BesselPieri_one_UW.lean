-- Prove2me | Theorems.hex_0a.hex_c6.Thm_GlobalTheory_BesselPieri_one_UW
-- name    : GlobalTheory.BesselPieri.one_UW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:29:58.25029+00:00
-- url     : https://prove2.me/theorems/0ac6bc65-83db-5c51-b7ff-b7ec3b55131e
-- title:
--   Bessel Pieri: one UW
-- statement:
--   The Bessel Pieri construction uses the one UW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorWeightedBesselGap.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorWeightedBesselGap.lean#L29-L30

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSumStatement
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
import Definitions.hex_51.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecayStatement
import Definitions.hex_17.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_HpkRowEsI
import Definitions.hex_d8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGap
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
open GlobalTheory GlobalTheory.BesselPieri

theorem GlobalTheory.BesselPieri.one_UW (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : (1 : Mx k r) ∈ Formalism.QuantumDeterminants.UWset k r z := by sorry
