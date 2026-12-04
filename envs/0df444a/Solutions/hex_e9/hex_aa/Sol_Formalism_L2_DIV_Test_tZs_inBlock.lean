-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tZs_inBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:26.945535+00:00
-- url     : https://prove2.me/submissions/e8d73d3f-eee2-4177-bc4d-a1bd50287d63

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_ea.hex_83.Thm_Formalism_L2_DIV_Test_tB_ZH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov
namespace Formalism.L2.DIV.Test
theorem _root_.solution : tZs.InBlock := by
  unfold DefSub.InBlock
  refine ⟨fun t => ?_, fun j t => ?_⟩
  · show tB.goodF tX ≤ tB.ZH ⊓ tB.goodF tX
    rw [tB_ZH]
    exact le_inf le_top le_rfl
  · show tB.goodF tX ≤ tB.ZH ⊓ tB.goodF tX
    rw [tB_ZH]
    exact le_inf le_top le_rfl
end Formalism.L2.DIV.Test
