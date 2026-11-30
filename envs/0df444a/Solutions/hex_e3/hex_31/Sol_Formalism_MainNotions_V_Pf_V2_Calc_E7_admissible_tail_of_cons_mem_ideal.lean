-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.admissible_tail_of_cons_mem_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:16.106004+00:00
-- url     : https://prove2.me/submissions/7249aa78-4840-410c-b881-7383cdbda9f0

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
import Theorems.hex_cd.hex_41.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_secs_cons_le_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {δ : Deg k} {σ : R}
    {ts : List (Deg k × R)} {J J' : Ideal R} (h : admitted 𝒜 ((δ, σ) :: ts) J) (hJ : J ≤ J')
    (hσ : σ ∈ J') : admitted 𝒜 ts J' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, hN.trans (sup_le (le_sup_of_le_left hJ) ((secs_cons_le_sup δ σ ts).trans
    (sup_le (le_sup_of_le_left ?_) le_sup_right)))⟩
  rwa [Ideal.span_singleton_le_iff_mem]
end Formalism.MainNotions.V.Pf.V2.Calc.E7
