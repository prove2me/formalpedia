-- Prove2me | solution 1 for P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:48:08.884243+00:00
-- url     : https://prove2.me/submissions/b7fa06b7-ec3a-4602-924b-b4b573be4e1d

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Theorems.hex_57.hex_f8.Thm_GlobalTheory_CoefDuty_Model_iotaO_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁) : Function.Injective a.φ := fun x y h =>
  iotaO_injective N₀ A₀ i₀ (by rw [← a.φ_iota, ← a.φ_iota, h])
end GlobalTheory.CoefDuty.Model
