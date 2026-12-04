-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ChiNMul.chiN_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:47:24.45315+00:00
-- url     : https://prove2.me/submissions/8c1c12a5-3953-4c76-9001-066ce0c1c33c

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_5c.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNMul
import Theorems.hex_e5.hex_4c.Thm_Formalism_L2_SG_Pf_ChiNMul_chiN_mul
import Theorems.hex_70.hex_1b.Thm_Formalism_L2_SG_Pf_ChiNMul_chiN_one
import Theorems.hex_a4.hex_5d.Thm_Formalism_L2_SG_NormCut_ncong_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ChiNMul
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.ChiNMul
theorem _root_.solution {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) (hcx : Formalism.L2.SG.NormCut.NCong X x) :
    chiN X x⁻¹ = (chiN X x)⁻¹ := by
  have h := chiN_mul X hx hcx (Formalism.L2.SG.NormCut.ncong_inv X hx hcx)
  rw [mul_inv_cancel, chiN_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm
end Formalism.L2.SG.Pf.ChiNMul
