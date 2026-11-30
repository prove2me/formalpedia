-- Prove2me | Theorems.hex_25.hex_29.Thm_UpperTheory_Esk_SummedOrbitIntegrals_meas_pair
-- name    : UpperTheory.Esk.SummedOrbitIntegrals.meas_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:34.62246+00:00
-- url     : https://prove2.me/theorems/25299947-ee79-4d5c-a402-dc3a0242229a
-- title:
--   Summed Orbit Integrals: meas pair
-- statement:
--   The Summed Orbit Integrals construction uses the meas pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L12-L19

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7b.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.SummedOrbitIntegrals
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]

theorem UpperTheory.Esk.SummedOrbitIntegrals.meas_pair [Countable α] {E : Type*} [MeasurableSpace E] {f : α → β → E} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun q : α × β => f q.1 q.2) := by sorry
