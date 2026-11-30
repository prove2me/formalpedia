-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.isParAt_parWith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:35.50474+00:00
-- url     : https://prove2.me/submissions/2390db13-dbde-42b2-ae64-e989ee6a6569

import Mathlib
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D) (Mb : Ideal (𝓞 D.host.E)) (h : IsHalf D Mb)
    (Xo : ∀ j, Moduli (datAt D j) (levelAt D Mb h)) : IsParAt D Mb (parWith D hF hz Mb h Xo) := by
  refine ⟨⟨⟨rfl, rfl, rfl, tauEmb_sqrt D⟩, ⟨rfl, rfl⟩, eOf_spec D hF, fun j hj => ?_⟩, rfl, datAt_rank_pos D⟩
  show IsDatW D j (datAt D j)
  unfold datAt
  rw [dif_pos hj]
  unfold datumW datumOfRecord
  exact isDatW_datumOf D _ j _ _
end GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients
