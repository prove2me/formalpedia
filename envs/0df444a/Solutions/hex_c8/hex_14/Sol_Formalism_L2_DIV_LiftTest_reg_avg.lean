-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.reg_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:54:02.425155+00:00
-- url     : https://prove2.me/submissions/62007233-f952-49d1-a173-2a0668cf3e4a

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_4e.hex_79.Thm_Formalism_L2_DIV_LiftTest_reg_coeff
import Theorems.hex_05.hex_ec.Thm_Formalism_L2_DIV_CSD_I_actMat
import Theorems.hex_a7.hex_e2.Thm_Formalism_L2_DIV_Test_regAct_apply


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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution (x : Fin (regCSD ℚ G).dim → ℚ) (c : G) :
    ((regCSD ℚ G).I ((regE G).mulVec x) : G → ℚ) c =
      (Fintype.card G : ℚ)⁻¹ * ∑ g : G, ((regCSD ℚ G).I x : G → ℚ) g := by
  unfold regE CSD.gaMat
  rw [Matrix.sum_mulVec, map_sum, Finset.sum_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft c) (fun g => (Fintype.card G : ℚ)⁻¹ * ((regCSD ℚ G).I x : G → ℚ) g)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_mulVec, map_smul, reg_coeff, CSD.I_actMat]
  show (1 / (Fintype.card G : ℚ)) * (((regAct ℚ G t ((regCSD ℚ G).basis.equivFun.symm x)).1 : G → ℚ) c) = _
  rw [regAct_apply, one_div]
  rfl
end Formalism.L2.DIV.LiftTest
