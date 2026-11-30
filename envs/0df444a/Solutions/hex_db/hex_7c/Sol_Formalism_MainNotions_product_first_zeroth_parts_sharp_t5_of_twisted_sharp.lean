-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_of_twisted_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:03.190176+00:00
-- url     : https://prove2.me/submissions/36e3e706-96c4-4741-a907-6e311a00420b

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_6f.hex_fe.Thm_Formalism_MainNotions_product_first_zeroth_parts_unramified_at_reference_tuple
import Theorems.hex_ad.hex_9a.Thm_Formalism_MainNotions_product_first_zeroth_parts_sharp_t5_twist_at_of_all
import Theorems.hex_58.hex_1f.Thm_Formalism_MainNotions_product_first_zeroth_parts_sharp_t5_packet_shape_of_twisted
import Theorems.hex_25.hex_3d.Thm_Formalism_MainNotions_product_first_zeroth_parts_col_heq
import Theorems.hex_c1.hex_e6.Thm_Formalism_MainNotions_product_first_zeroth_parts_eMu0_symm_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (hE : ReferenceTupleIdentity D u) (h : TupleChainSharpColumnValuation Dx T u) :
    Conclusion5Sharp D u := by
  intro w hw c n hc hn x hx
  obtain ⟨y, hy, he⟩ := sharp_t5_packet_shape_of_twisted T u D.what₂.mu0 (sharp_t5_twist_at_of_all Dx T u h _ (unramified_at_reference_tuple D Dx u)) w hw c n hc hn x hx
  refine ⟨(T.eMu0 u D.R.m le_rfl).symm y, eMu0_symm_loc T u D.R.m le_rfl w y hy, ?_⟩
  have h1 := T.eMu0_emb u D.R.m le_rfl ((T.eMu0 u D.R.m le_rfl).symm y)
  rw [LinearEquiv.apply_symm_apply, he] at h1
  exact eq_of_heq (h1.symm.trans (col_heq (D.memberColumns_twistedChain_base u) _ _ _ (hE _)))
end Formalism.MainNotions.product_first_zeroth_parts
