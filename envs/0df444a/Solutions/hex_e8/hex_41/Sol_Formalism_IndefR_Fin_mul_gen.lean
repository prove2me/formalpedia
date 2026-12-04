-- Prove2me | solution 1 for Formalism.IndefR.Fin.mul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:12:05.228991+00:00
-- url     : https://prove2.me/submissions/968617d9-a184-45fa-85e9-fabec012f6de

import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Theorems.hex_3a.hex_d2.Thm_Formalism_IndefR_Fin_jF_tmul
import Theorems.hex_eb.hex_83.Thm_Formalism_IndefR_Fin_mul_pairA
import Theorems.hex_a4.hex_1f.Thm_Formalism_IndefR_Fin_finPart_tmul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (a : AE D) (α : Af D.host.F) (m : D.host.E) :
    a * (pairA D.host.F 0 α ⊗ₜ[D.host.F] m) =
      jF D (finPart D a * (α ⊗ₜ[D.host.F] (1 : D.host.E))) * ((1 : AF D.host.F) ⊗ₜ[D.host.F] m) := by
  induction a using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul, map_zero, zero_mul]
  | tmul x z =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_pairA, finPart_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      jF_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_mul, map_add, add_mul]
end Formalism.IndefR.Fin
