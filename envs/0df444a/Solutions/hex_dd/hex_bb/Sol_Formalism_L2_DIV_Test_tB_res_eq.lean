-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tB_res_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:37:38.741162+00:00
-- url     : https://prove2.me/submissions/fc0d7978-59b8-4960-9ea5-e754ba7b9153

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
import Theorems.hex_1a.hex_5b.Thm_Formalism_L2_DIV_BlockDat_blockProd_ne_zero
import Theorems.hex_09.hex_07.Thm_Formalism_L2_DIV_BlockDat_exists_of_partF_ne_bot
import Theorems.hex_2a.hex_35.Thm_Formalism_L2_DIV_Test_tB_hasRes
import Theorems.hex_4b.hex_55.Thm_Formalism_L2_Col_eq_of_occurs_of_le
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
theorem _root_.solution {Sg : Unit → ℚ[X]} (h : tB.partF Sg ≠ ⊥) : Sg = fun _ => 1 := by
  obtain ⟨x, hx, hocc⟩ := tB.exists_of_partF_ne_bot h
  have hxx : x = x0 := funext fun i =>
    eq_of_occurs_of_le (op := tB.op) hocc ((maxGen_smul_one (V := tB.S.Forms) (x0 i)).symm ▸ le_top)
  subst hxx
  funext P
  exact mul_right_cancel₀ (tB.blockProd_ne_zero P) (((hx P).symm.trans (tB_hasRes P)))
end Formalism.L2.DIV.Test
