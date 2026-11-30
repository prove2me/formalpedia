-- Prove2me | solution 1 for GlobalTheory.RayZeta.isRayFun_rayIndicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:10.972351+00:00
-- url     : https://prove2.me/submissions/d62fe6c6-0691-4492-876c-d4cc9133015a

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Theorems.hex_70.hex_28.Thm_GlobalTheory_RayZeta_rayRel_symm
import Theorems.hex_30.hex_23.Thm_GlobalTheory_RayZeta_rayRel_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.RayZeta
variable {K : Type} [Field K] [NumberField K] {𝔣 : Ideal (𝓞 K)}
namespace GlobalTheory.RayZeta
theorem _root_.solution (𝔞 : Ideal (𝓞 K)) : IsRayFun 𝔣 (rayIndicator 𝔣 𝔞) := fun I J _ _ e => by
  have : RayRel K 𝔣 I 𝔞 ↔ RayRel K 𝔣 J 𝔞 := ⟨rayRel_trans (rayRel_symm e), rayRel_trans e⟩
  unfold rayIndicator
  rw [this]
end GlobalTheory.RayZeta
