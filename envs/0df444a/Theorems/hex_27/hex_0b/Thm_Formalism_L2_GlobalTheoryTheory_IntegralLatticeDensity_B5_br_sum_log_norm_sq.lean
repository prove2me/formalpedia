-- Prove2me | Theorems.hex_27.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_sum_log_norm_sq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sum_log_norm_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:21:14.683131+00:00
-- url     : https://prove2.me/theorems/270b6477-4a7d-59b4-aa88-c7118c2a4197
-- title:
--   B5: br sum log norm sq
-- statement:
--   The B5 construction uses the br sum log norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/NormSum.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/NormSum.lean#L13-L23

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_25.hex_09.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_NormSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sum_log_norm_sq (M : IntermediateField ℚ ℂ) [NumberField M] (s : M) (hs : s ≠ 0) :
    ∑ ρ : M →ₐ[ℚ] ℂ, Real.log (‖ρ s‖ ^ 2) = 2 * Real.log |((Algebra.norm ℚ s : ℚ) : ℝ)| := by sorry
