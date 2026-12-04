-- Prove2me | solution 1 for Formalism.ExponentWindows.E.theorem_E_primitive_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:47.99086+00:00
-- url     : https://prove2.me/submissions/963113e8-a27c-402d-b5b1-75184f579b73

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_cb.hex_6d.Thm_Formalism_ExponentWindows_E_Prim_baseGood
import Theorems.hex_e6.hex_88.Thm_Formalism_ExponentWindows_E_Prim_latGood
import Theorems.hex_37.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_extGood
import Theorems.hex_a8.hex_8c.Thm_Formalism_ExponentWindows_E_Prim_arcHyp
import Theorems.hex_a7.hex_d0.Thm_Formalism_ExponentWindows_E_theorem_E_full_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
namespace Formalism.ExponentWindows.E
theorem _root_.solution : ThmEPrim := by
  intro O _ _ _ ϖ hϖ B e n _ Cu H j g G hh sig rr kap ellmax V₁ V₂ V₀ _ _ _ _ _ _ L₁ L₂ L₀ e₀ h
    Zf₁ Zf₂ hB hN hL₁ hL₂ hU hBK hA κ hκ
  have hM1 : 1 ≤ parM B.ℓ hh g := by
    unfold parM
    exact Nat.le_add_left 1 _
  refine theorem_E_full_form O ϖ hϖ B n Cu (LamOf B Cu H) j (parM B.ℓ hh g) g sig rr
    (parA sig rr g ellmax) kap V₁ V₂ V₀ L₁ L₂ L₀ e₀ h Zf₁ Zf₂ hM1 (Prim.baseGood hB hN.g_le_h j)
    (Prim.latGood hϖ hB hN hL₁) (Prim.latGood hϖ hB hN hL₂) hN.j_le_ell hU.φ_fix hU.γ_fix
    hBK.smul hBK.rho (fun κ hκ => ?_) ?_ (fun c hc => ?_) κ hκ
  · obtain ⟨Y, hrep, hY⟩ := hBK.ext κ hκ
    exact ⟨Y, hrep, Prim.extGood hϖ hB hN.G_le_g _ hU hY⟩
  · unfold parA
    first
      | omega
      | nlinarith [Nat.zero_le (2 * g * ellmax)]
  · exact Prim.arcHyp hϖ hB (hN.ell_le c hc) (hA c hc)
end Formalism.ExponentWindows.E
