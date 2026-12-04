-- Prove2me | solution 1 for Formalism.L2.Ker.lc_rowAct_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:36.249035+00:00
-- url     : https://prove2.me/submissions/3089f62b-0347-4817-b8c9-61f761dfee91

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_b7.hex_15.Thm_Formalism_UG_P_wlocal_rowAct_mul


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
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) (p : MvPolynomial (Fin k × Fin k) ℂ) :
    rowAct ℂ B (rowAct ℂ A p) = rowAct ℂ (A * B) p := by
  rw [Formalism.UG.P.wlocal_rowAct_mul]; rfl
end Formalism.L2.Ker
