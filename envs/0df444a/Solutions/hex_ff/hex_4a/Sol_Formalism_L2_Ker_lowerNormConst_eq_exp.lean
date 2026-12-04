-- Prove2me | solution 1 for Formalism.L2.Ker.lowerNormConst_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:47.572076+00:00
-- url     : https://prove2.me/submissions/421c878f-d2bf-44b0-b0c4-f9d64c1cc945

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_b7.hex_d5.Thm_Formalism_L2_Ker_cBr_ne_zero
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_df.hex_b8.Thm_Formalism_L2_Ker_nm_kapR_pos
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_product_first_zeroth_parts_interlaceTr
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
namespace Formalism.L2.Ker
theorem _root_.solution (hI : (D.fm u).SgInterlace) :
    lowerNormConst D u = Real.exp (∑ τ, (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℝ) * Real.log ((D.mem u).A.T : ℝ) +
      (2 * Real.log |((cBr (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) : ℤ) : ℝ)| +
        Real.log (kapBr ℝ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))))) := by
  have hT : (0 : ℝ) < ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.pos
  rw [Real.exp_sum]
  unfold lowerNormConst
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hI' : Br.Interlace (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) :=
    (interlace_iff _ _ (Nm_succ D.R)).1 (interlaceTr D u hI τ)
  have hS := sameShiftTr D u τ (interlaceTr D u hI τ)
  have hc : ((cBr (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast cBr_ne_zero _ _ _ hI'
  have hk := nm_kapR_pos _ _ _ hI' hS
  rw [Real.exp_add, Real.exp_add, Real.exp_log hk, two_mul, Real.exp_add, Real.exp_log (abs_pos.mpr hc), abs_mul_abs_self,
    mul_comm (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℝ)), ← Real.rpow_def_of_pos hT]
  rw [show (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℝ)) = ((-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ)) : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_intCast]
  ring
end Formalism.L2.Ker
