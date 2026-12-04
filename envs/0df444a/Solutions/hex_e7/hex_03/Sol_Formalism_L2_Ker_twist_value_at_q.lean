-- Prove2me | solution 1 for Formalism.L2.Ker.twist_value_at_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:16.401089+00:00
-- url     : https://prove2.me/submissions/43d876e2-e00d-46fc-aa3c-d8f93da01211

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Theorems.hex_1a.hex_a8.Thm_Formalism_L2_Ker_xv_coe
import Theorems.hex_e8.hex_d7.Thm_Formalism_L2_Ker_xv_supp
import Theorems.hex_be.hex_1c.Thm_Formalism_L2_Ker_xv_cong
import Theorems.hex_d0.hex_ed.Thm_Formalism_L2_Ker_xv_other
import Theorems.hex_14.hex_89.Thm_Formalism_L2_Ker_qVal_spec_tup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P
namespace Formalism.L2.Ker
theorem _root_.solution : XiQ := by
  intro F E _ _ _ _ _ L _ S ξ v P hv hq w b hw hb1 hb2
  exact qVal_spec_tup ξ P hq v hv (locId E v w) (xvY v b) (xv_coe v w b hw) (xv_supp v w) (xv_cong v P hv b _ 2 hb1)
    (fun P' hne => xv_other v P' b (hb2 P' hne))
end Formalism.L2.Ker
