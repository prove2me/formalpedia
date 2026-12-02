-- Prove2me | Theorems.hex_33.hex_32.Thm_Formalism_L2_Pj_I2FramePointLemmas_log_bound
-- name    : Formalism.L2.Pj.I2FramePointLemmas.log_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:22.27838+00:00
-- url     : https://prove2.me/theorems/3332ba3a-760f-5760-8b94-6b2ef48ea8bb
-- title:
--   I2 Frame Point Lemmas: log bound
-- statement:
--   The I2 Frame Point Lemmas construction uses the log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L150-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L150-L230

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Pj.I2FramePointLemmas.log_bound (X : PT E) {dg : ℕ} (P : Par X dg) (n : ℕ) (hn : 1 ≤ n) (M : ℕ) (hq : P.q = M ^ 2)
    (tableLineDegreeFive cc PP : ℝ)
    (hP14 : (1 / 2 : ℝ) * ((PT.f E : ℝ) * X.r * n * Real.log P.q +
      n * (Real.log 24 + (dstar (E := E) P.m : ℝ) / 2 * Real.log (2 * (dstar (E := E) P.m : ℝ))) +
      (X.r + 2) * Real.log 2) ≤ tableLineDegreeFive)
    (hPP : 16200 * Real.pi * n * (P.m : ℝ) ^ 4 * (dstar (E := E) P.m : ℝ) ^ 4 ≤ PP)
    (hcc : cc = RR (E := E) * PP * (dg : ℝ) ^ 2 / P.q) :
    dg * Real.log M - Real.log (P.Jbound n) / 2 ≤ tableLineDegreeFive * dg + cc * P.ph := by sorry
