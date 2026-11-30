-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partner_fourth_arc_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:32.511724+00:00
-- url     : https://prove2.me/submissions/765df453-1061-43dc-b73c-f1644862020f

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_bb.hex_df.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6
import Theorems.hex_d2.hex_50.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_isUnit_one_add_X
import Theorems.hex_e9.hex_53.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
theorem _root_.solution : GammaCongruentArcFromStart := by
  intro O _ B n _ V _ _ L c ell H h3 h4 h9 hX w hw
  set Λ := Formalism.ExponentWindows.abelian₂ B.p H ell with hΛ
  set P := L.pull (c - (ell : ZMod n)) ell with hP
  have hw' : Λ • w ∈ P := hw
  have hc : c - (ell : ZMod n) + (ell : ZMod n) = c := sub_add_cancel _ _
  have h1 := γ_sub_pull L h3 h4 h9 ell hw'
  rw [hc] at h1
  obtain ⟨p', hp', hpe⟩ := mem_sm.1 h1
  obtain ⟨a, ha⟩ := γLam B h3 h4 H ell
  obtain ⟨u, hu⟩ := isUnit_one_add_X a

  have h2 : (1 + X * a) • (Λ • L.γ c w) ∈ P := by
    have : (1 + X * a) • (Λ • L.γ c w) = L.γ c (Λ • w) := by
      rw [L.γ_semi, ha, smul_smul, mul_comm]
    rw [this]
    have := P.add_mem (sm_le _ _ h1) hw'
    simpa using this
  have h3' : Λ • L.γ c w ∈ P := by
    have := P.smul_mem ((u⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) h2
    rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at this
  obtain ⟨w', hw'e⟩ := hX.2 (L.γ c w - w)
  have hw'e : (X : PowerSeries O) • w' = L.γ c w - w := hw'e
  refine mem_sm.2 ⟨w', ?_, hw'e⟩
  change Λ • w' ∈ P
  have h5 : (X : PowerSeries O) • (Λ • w') = (X : PowerSeries O) • (p' - a • (Λ • L.γ c w)) := by
    rw [smul_comm, hw'e, smul_sub (X : PowerSeries O), hpe, L.γ_semi, ha, ← hΛ, smul_sub,
      smul_smul X a, mul_add, mul_one, add_smul, mul_smul Λ, smul_comm Λ (X * a)]
    abel
  rw [hX.1 h5]
  exact P.sub_mem hp' (P.smul_mem _ h3')
end Formalism.ExponentWindows.E
