-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_lowN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:18:44.831136+00:00
-- url     : https://prove2.me/submissions/2b5f38ee-1870-4191-a0f2-b3b447e1b1cb

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_c2.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_geC_of_norm
import Theorems.hex_63.hex_e6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_Rp_le_ball
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_92.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_applyD_map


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
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hNm : ea_RestNorm Y) (hS : ea_RestSU X Y) (hA : admitted D X Y) (v : X.Pl)
    (j : ℕ) (P : X.ColCh j → MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) (g : ℝ)
    (hK : ∀ (K' : Type) [NormedField K'] [IsUltrametricDist K'] [Algebra (K0 p) K'] (vp : K')
      (u : Fin (X.G.P.n' v) → K') (F : MvPowerSeries (X.ZA j) K'), vp ^ (p ^ 2 - 1) = (p : K') →
      ‖(p : K')‖ = (p : ℝ)⁻¹ → (∀ s, ‖u s‖ ≤ 1) →
      ea_InClassA X (ea_ball K') j (X.hhA K' j v u) (atPi vp F) → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ‖MvPolynomial.coeff n (applyD (P I) F)‖ ≤ (p : ℝ) ^ (-g)) :
    ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U) →
      ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
        Y.geC (MvPolynomial.coeff n (applyD (P I)
          (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)))) g := by
  intro U hU I n
  obtain ⟨E⟩ := hNm
  obtain ⟨u, hu, hcls⟩ := hS (hA.1 p) hA.2.2.2.1 v j U hU E.K' (ea_ball E.K') E.vp E.vp_pow (ea_Rp_le_ball Y E)
    fun x hx => (E.ball x).2 hx
  have h1 := hK E.K' E.vp u _ E.vp_pow E.norm_p hu hcls I n
  rw [ea_applyD_map, MvPolynomial.coeff_map] at h1
  exact ea_geC_of_norm Y E h1
end Formalism.MainNotions.FormalGroupSystem.Pf
