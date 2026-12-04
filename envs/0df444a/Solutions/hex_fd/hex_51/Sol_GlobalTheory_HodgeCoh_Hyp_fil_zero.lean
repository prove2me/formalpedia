-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.Hyp.fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:13.248829+00:00
-- url     : https://prove2.me/submissions/75f0902c-3eb7-4128-b035-73ccfa204fe2

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Theorems.hex_f3.hex_61.Thm_GlobalTheory_HodgeCoh_Hyp_mk_surjective
import Theorems.hex_12.hex_74.Thm_GlobalTheory_HodgeCoh_TotF_zero
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_HodgeCoh_HypF_mk_surjective
import Theorems.hex_b5.hex_ac.Thm_GlobalTheory_HodgeCoh_Hyp_mem_fil
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.HodgeCoh
namespace Hyp
theorem _root_.solution (n : ℕ) : Hyp.fil F 0 n = ⊤ := eq_top_iff.2 fun x _ ↦ by
  obtain ⟨c, rfl⟩ := Hyp.mk_surjective F n x
  exact Hyp.mem_fil.2 ⟨c, by rw [TotF_zero]; trivial, rfl⟩
end Hyp
end GlobalTheory.HodgeCoh
