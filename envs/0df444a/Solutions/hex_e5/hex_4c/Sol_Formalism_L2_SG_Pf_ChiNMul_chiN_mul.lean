-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ChiNMul.chiN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:33.661142+00:00
-- url     : https://prove2.me/submissions/ac933d3b-827a-4f7c-bb0a-ee38fb8d03f6

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_5c.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNMul
import Theorems.hex_68.hex_7b.Thm_Formalism_L2_SG_Pf_ChiNMul_gB_ne_zero
import Theorems.hex_a3.hex_38.Thm_Formalism_L2_SG_Pf_ChiNMul_hfe
import Theorems.hex_ab.hex_c7.Thm_Formalism_L2_SG_Pf_ChiNMul_hfz
import Theorems.hex_9f.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_ChiNMul_e_step__ef6c161db176
import Theorems.hex_fa.hex_9c.Thm_P2M_Formalism_L2_SG_Pf_ChiNMul_nxt_cong__e2cfa5b71c1f
import Theorems.hex_81.hex_83.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Me_Q
import Theorems.hex_55.hex_25.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sum
import Theorems.hex_29.hex_52.Thm_Formalism_L2_SG_Pf_unitaryCongruence_nxt_Z
import Theorems.hex_ae.hex_01.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_mul_of_Z
import Theorems.hex_e8.hex_04.Thm_Formalism_L2_SG_Pf_unitaryCongruence_term_Z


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
theorem _root_.solution {x y : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) (hcx : Formalism.L2.SG.NormCut.NCong X x)
    (hcy : Formalism.L2.SG.NormCut.NCong X y) : chiN X (x * y) = chiN X x * chiN X y := by
  unfold chiN
  refine psi_mul_of_Z X.B.I X.B.g X.psiEf_add X.psiEf_int (gB_ne_zero X) ?_
  have hf0 : ∀ a, X.f0 a ∈ X.B.I.Lf := fun a => (X.vectorsInLattice.1 a).2
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Z_sum X.B.I X.B.g _ _ fun a _ => ?_
  exact term_Z X.B.I X.B.g _ _ (nxt_Z X.B.I X.B.g X.e0 X.f0 X.z0 (hfe X) (hfz X) a)
    (Me_Q X.B.I X.B.g X.e0 X.f0 hf0 (hfe X) a (e_step' X hx hcx.1 a _ (nxt_cong' X hcy a)))
end Formalism.L2.SG.Pf.ChiNMul
