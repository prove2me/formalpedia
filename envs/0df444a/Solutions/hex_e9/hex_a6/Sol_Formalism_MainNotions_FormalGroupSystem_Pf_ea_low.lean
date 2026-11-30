-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:28:17.226357+00:00
-- url     : https://prove2.me/submissions/e163f24a-f4ff-47dc-b206-487bc0766f81

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_e2.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_ext
import Theorems.hex_4d.hex_13.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_geC_of
import Theorems.hex_a1.hex_92.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_applyD_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hS : ea_RestSU X Y) (hA : admitted D X Y) (v : X.Pl) (j : ℕ)
    (P : X.ColCh j → MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) (g : ℝ)
    (hK : ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K') (vp : K')
      (F : MvPowerSeries (X.ZA j) K'), ea_Cls X j v K' R' vp F → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ea_geR p R' (MvPolynomial.coeff n (applyD (P I) F)) g) :
    ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U) →
      ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
        Y.geC (MvPolynomial.coeff n (applyD (P I)
          (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)))) g := by
  intro U hU I n
  obtain ⟨R', vp, hvp, hRp, hval, htr⟩ := ea_ext Y
  have hcls := hS (hA.1 p) hA.2.2.2.1 v j U hU (ea_K Y) R' vp hvp hRp fun x hx => (htr x).2 hx
  have h1 := hK (ea_K Y) R' vp _ ⟨hvp, hRp, hval, hcls⟩ I n
  rw [ea_applyD_map, MvPolynomial.coeff_map] at h1
  exact ea_geC_of Y R' htr h1
end Formalism.MainNotions.FormalGroupSystem.Pf
