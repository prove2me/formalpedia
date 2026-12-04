-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tB_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:37:49.325779+00:00
-- url     : https://prove2.me/submissions/2f04ca7a-638a-48bc-bf05-0571c04b3af1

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
import Theorems.hex_26.hex_3e.Thm_Formalism_L2_DIV_Test_mem_cmMax_rat
import Theorems.hex_98.hex_1f.Thm_Formalism_L2_DIV_Test_rat_isConjAt
import Theorems.hex_ac.hex_c4.Thm_Formalism_L2_DIV_Test_regAct_good
import Theorems.hex_51.hex_64.Thm_Formalism_L2_DIV_Test_reg_H_posDef
import Theorems.hex_68.hex_66.Thm_Formalism_L2_DIV_Test_reg_good
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one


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
theorem _root_.solution : tB.Ok 1 where
  good := reg_good ℚ G3
  hrat _ _ := mem_cmMax_rat _
  hpos v := reg_H_posDef ℚ G3 v (rat_isConjAt v)
  act := regAct_good ℚ G3
  actRat _ _ _ := mem_cmMax_rat _
  comm i j := by
    apply LinearMap.ext
    intro v
    show x0 i • (x0 j • v) = x0 j • (x0 i • v)
    exact smul_comm _ _ _
  split i := top_unique (le_iSup_of_le (x0 i) (maxGen_smul_one (x0 i)).ge)
  opG i g := by
    apply LinearMap.ext
    intro v
    show x0 i • (tB.r g v) = tB.r g (x0 i • v)
    exact (map_smul _ _ _).symm
  blocks := ⟨le_rfl, List.cons_ne_nil _ _, fun ν hν P => by
    have hν' : ν = fun _ => (5 : ℚ) := List.mem_singleton.1 hν
    subst hν'
    norm_num⟩
  q_pos _ := show 0 < 2 by norm_num
  pl_inj := Function.injective_id
end Formalism.L2.DIV.Test
