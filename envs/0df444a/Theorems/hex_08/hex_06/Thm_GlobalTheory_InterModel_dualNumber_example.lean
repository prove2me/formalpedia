-- Prove2me | Theorems.hex_08.hex_06.Thm_GlobalTheory_InterModel_dualNumber_example
-- name    : GlobalTheory.InterModel.dualNumber_example
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:22.532778+00:00
-- url     : https://prove2.me/theorems/08066fb1-93e9-5e21-a74c-2bdc5156d0cc
-- title:
--   Inter Model: dual Number example
-- statement:
--   The Inter Model construction uses the dual Number example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L85-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L85-L116

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]

theorem GlobalTheory.InterModel.dualNumber_example :
    letI := algebraΓSpecOf k (.of (DualNumber k))
    interNumSub k ⊥ (![] : Fin 0 → LB (Spec (.of (DualNumber k)))) = 2 ∧
    interNumRed k ⊤ (![] : Fin 0 → LB (Spec (.of (DualNumber k)))) = 1 := by sorry
