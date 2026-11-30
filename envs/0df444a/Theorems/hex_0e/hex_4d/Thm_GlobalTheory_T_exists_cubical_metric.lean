-- Prove2me | Theorems.hex_0e.hex_4d.Thm_GlobalTheory_T_exists_cubical_metric
-- name    : GlobalTheory.T.exists_cubical_metric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:01:41.654272+00:00
-- url     : https://prove2.me/theorems/0e4d4bbf-a53a-5a82-803e-87da07f9e97d
-- title:
--   T: exists cubical metric
-- statement:
--   The T construction uses the exists cubical metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalMetricStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalMetricStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetric
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cubical_metric : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r → InducesPolarisation B τ (stdLat g) j → ∃ h, IsCubicalMetric B τ j r h := by sorry
