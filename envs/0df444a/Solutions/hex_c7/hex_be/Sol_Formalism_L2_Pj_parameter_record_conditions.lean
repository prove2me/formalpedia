-- Prove2me | solution 1 for Formalism.L2.Pj.parameter_record_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:42.238142+00:00
-- url     : https://prove2.me/submissions/b80f2560-c508-4384-8a23-cd2dedb97f40

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_9b.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFDOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Theorems.hex_7d.hex_32.Thm_Formalism_L2_Pj_eOf_spec
import Theorems.hex_1e.hex_37.Thm_Formalism_L2_Pj_isDatW_datumOf
import Theorems.hex_bb.hex_24.Thm_Formalism_L2_Pj_tauEmb_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D)
    (hDat : ∀ j, InR D j → ∃ hI : DatInt D j, DatLaws D j hI) (hN : N1ab) : (parameterOfRecord D hF hz hDat hN).Pins := by
  refine ⟨⟨rfl, rfl, rfl, tauEmb_sqrt D⟩, levelG_M D _, eOf_spec D hF, fun j hj => ?_⟩
  show IsDatW D j (datumAtLift D (unramBridge D.host.E (cmUnram_conj D)) hDat j)
  unfold datumAtLift
  rw [dif_pos hj]
  exact isDatW_datumOf D _ j _ _
end Formalism.L2.Pj
