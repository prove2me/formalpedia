-- Prove2me | solution 1 for GlobalTheory.RayFieldCompare.closure_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:18.925678+00:00
-- url     : https://prove2.me/submissions/70e13475-efdb-4da2-90ca-d123ba804c2f

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_RayFieldCompare_mem_of_primeElt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayFieldCompare
theorem _root_.solution (𝔪 : Ideal (𝓞 K)) :
    Subgroup.closure (integral 𝔪 : Set (idealsPrimeTo 𝔪)) = ⊤ :=
  mem_of_primeElt 𝔪 _ fun 𝔭 h => Subgroup.subset_closure
    ⟨𝔭.asIdeal, 𝔭.ne_bot, by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have := 𝔭.isMaximal.eq_of_le hne le_sup_left
      exact h (Ideal.dvd_iff_le.2 (this ▸ le_sup_right)), rfl⟩
end GlobalTheory.RayFieldCompare
