-- Prove2me | Theorems.hex_3b.hex_a1.Thm_GlobalTheory_HolDict_Chart_adj_anti
-- name    : GlobalTheory.HolDict.Chart.adj_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:54:52.027151+00:00
-- url     : https://prove2.me/theorems/3ba1f6c4-214f-55f6-bde4-379dd4c3932b
-- title:
--   Chart: adj anti
-- statement:
--   The Chart construction uses the adj anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L215-L219

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} (hH : ∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0)
include hH
omit [DecidableEq ι]

theorem GlobalTheory.HolDict.Chart.adj_anti (a b : Alg n ι) : adj Hm (a * b) = adj Hm b * adj Hm a := by sorry
