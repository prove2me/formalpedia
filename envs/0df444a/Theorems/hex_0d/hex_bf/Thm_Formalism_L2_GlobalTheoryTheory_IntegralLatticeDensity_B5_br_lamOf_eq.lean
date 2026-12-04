-- Prove2me | Theorems.hex_0d.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_lamOf_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_lamOf_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:21:33.619057+00:00
-- url     : https://prove2.me/theorems/0dbf3c6f-17ed-5618-b2a9-78de1e07a2d9
-- title:
--   B5: br lam Of eq
-- statement:
--   The B5 construction uses the br lam Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/Bridge.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/Bridge.lean#L26-L27

import Mathlib
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_AreaLatIOfDiscr
import Definitions.hex_0c.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EisensteinSeries_DslopePhiCDifferentiableAt
import Definitions.hex_9f.hex_fd.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EisensteinSeries_RemLipTermB
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_DifferentIdeal_CoeIdealDifferentNeZero
import Definitions.hex_c9.hex_a5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_DifferentIdeal_AbsNormInvMulDifferent
import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_lamOf_eq (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) :
    lamOf D cc δ = latI (brPhi D) cc δ := by sorry
