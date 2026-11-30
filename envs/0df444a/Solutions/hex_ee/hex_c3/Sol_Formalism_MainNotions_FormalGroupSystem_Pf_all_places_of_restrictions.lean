-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.all_places_of_restrictions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:27:30.859437+00:00
-- url     : https://prove2.me/submissions/300c3e00-9981-43b7-829b-ac57b6a1e1c7

import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
import Definitions.hex_a3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AllPlacesOfRestrictions
import Theorems.hex_e7.hex_24.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hhA_const
import Theorems.hex_cc.hex_93.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ThZA_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_71.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_expK
import Theorems.hex_0e.hex_95.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mono
import Theorems.hex_60.hex_69.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mul
import Theorems.hex_91.hex_21.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_prod
import Theorems.hex_dc.hex_a5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_atPi_mul
import Theorems.hex_e3.hex_f2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exp_change
import Theorems.hex_93.hex_63.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inProd_of_exp
import Theorems.hex_35.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piFact
import Theorems.hex_25.hex_d5.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y)
    (hE : RestSExpA X) (hI : RestSIntA X) : ExpansionsMultiply D X Y := by
  intro j hj La La' h1 h2 φ K' _ _ _ _ R' vp hvp hRp hR1
  obtain ⟨Ph, U, hTh, hU, _, hbe, hPh⟩ := hA.2.2.1 j hj La La' h1 h2 φ
  obtain ⟨u, hu, V, hV, hEq⟩ := hE (hA.1 p) Y.be hbe j Ph hPh Y.Kc K' vp hvp
  refine ⟨u, fun v s => hRp (hu v s), fun h' hh' => ?_⟩
  choose h0' G hG hGE using hh'
  have hW := hI j Y.Kc Y.Oc U hU K' R' vp hvp hRp hR1
  have hc : ∀ k : ℕ, (vp ^ (p + 1)) ^ k * ((k.factorial : K'))⁻¹ ∈ R' := fun k => hRp (piFact p K' vp hvp k)
  have e1 : atPi vp (MvPowerSeries.map (algebraMap Y.Kc K') (X.ThZA Y.Kc j (Y.ThA j La La' φ))) =
      (∏ v, expK (-(MvPowerSeries.C (vp ^ (p + 1) / (p : K')) * h' v))) *
        ((∏ v, expK (MvPowerSeries.C (vp ^ (p + 1)) * G v)) * V *
          atPi vp (MvPowerSeries.map (algebraMap Y.Kc K') (X.ThZA Y.Kc j U))) := by
    rw [hTh, ThZA_mul, map_mul, atPi_mul, hEq,
      Finset.prod_congr rfl fun v _ => exp_change K' (vp ^ (p + 1)) (X.hhA K' j v (u v)) (h' v) (G v)
        (hhA_const X K' j v (u v)) (h0' v) (hGE v), Finset.prod_mul_distrib]
    ring
  rw [e1]
  exact inProd_of_exp (pK'_ne p K') hc h' h0'
    (IntR_mul (IntR_mul (IntR_prod _ _ fun v _ => IntR_expK hc (hG v)) (IntR_mono hRp hV)) hW)
end Formalism.MainNotions.FormalGroupSystem.Pf
