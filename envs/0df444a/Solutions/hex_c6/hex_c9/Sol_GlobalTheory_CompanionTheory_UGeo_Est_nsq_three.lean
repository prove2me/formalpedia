-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.Est.nsq_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:14:41.042477+00:00
-- url     : https://prove2.me/submissions/105a2758-97c0-4544-b2fe-2c9c5b39ec77

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_41.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBound
import Theorems.hex_3f.hex_c6.Thm_GlobalTheory_CompanionTheory_UGeo_Est_nsq_eq_re
import Theorems.hex_b7.hex_3c.Thm_GlobalTheory_CompanionTheory_UGeo_Est_nsq_proj
import Theorems.hex_aa.hex_80.Thm_GlobalTheory_CompanionTheory_PSubFlag_Pm_conj
import Theorems.hex_f3.hex_11.Thm_GlobalTheory_CompanionTheory_UGeo_Pm_idem
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_CompanionTheory_UGeo_Pp_conj
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_CompanionTheory_UGeo_Pp_idem
import Theorems.hex_3c.hex_18.Thm_GlobalTheory_CompanionTheory_UGeo_Pz_conj
import Theorems.hex_75.hex_87.Thm_GlobalTheory_CompanionTheory_UGeo_Pz_idem
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_CompanionTheory_UGeo_sum_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.Est
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UGeo.Est
theorem _root_.solution {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsGrad ε A) (y : Fin n → ℂ) :
    nsq y = nsq (Pm A *ᵥ y) + nsq (Pz A *ᵥ y) + nsq (Pp A *ᵥ y) := by
  rw [nsq_proj (Pm_conj hA) (Pm_idem hA), nsq_proj (Pz_conj hA) (Pz_idem hA),
    nsq_proj (Pp_conj hA) (Pp_idem hA), ← Complex.add_re, ← Complex.add_re, ← dotProduct_add,
    ← dotProduct_add, ← Matrix.add_mulVec, ← Matrix.add_mulVec, sum_proj, Matrix.one_mulVec, nsq_eq_re]
end GlobalTheory.CompanionTheory.UGeo.Est
