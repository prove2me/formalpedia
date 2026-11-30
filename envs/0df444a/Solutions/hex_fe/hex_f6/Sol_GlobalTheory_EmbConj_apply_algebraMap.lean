-- Prove2me | solution 1 for GlobalTheory.EmbConj.apply_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:35.79698+00:00
-- url     : https://prove2.me/submissions/dbff64e5-d25a-43c3-9a26-3e5583097aef

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Theorems.hex_52.hex_47.Thm_GlobalTheory_EmbConj_coe_stdInt
import Theorems.hex_88.hex_22.Thm_GlobalTheory_PadicComplexHost_isHausdorff
import Theorems.hex_e6.hex_19.Thm_GlobalTheory_padicInt_ringHom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EmbConj
theorem _root_.solution {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (t : Λ →+* 𝓞_ℂ_[p])
    (a : ℤ_[p]) : ((t (algebraMap ℤ_[p] Λ a) : 𝓞_ℂ_[p]) : ℂ_[p]) =
      algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℤ_[p] (PadicAlgCl p) a) := by
  haveI := isHausdorff p
  have h := GlobalTheory.padicInt_ringHom_ext p 𝓞_ℂ_[p] (t.comp (algebraMap ℤ_[p] Λ)) (stdInt p)
  rw [← coe_stdInt, ← h, RingHom.comp_apply]
end GlobalTheory.EmbConj
