-- Prove2me | solution 1 for UpperTheory.V.Stick.splitInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:32.308744+00:00
-- url     : https://prove2.me/submissions/d18c1086-c5d1-4854-9e19-b81a513a9de6

import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_RedRoot
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitInj
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_ad.Thm_UpperTheory_V_Stick_redRoot
import Theorems.hex_81.hex_a4.Thm_UpperTheory_V_Stick_sgO_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    Function.Injective (conjI M K (RingHom.ker π)) := by
  intro M _ K _ _ _ p _ π hp a b hab
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hz := (IsCyclotomicExtension.zeta_spec M ℚ K).toInteger_isPrimitiveRoot
  obtain ⟨hπz, -⟩ := redRoot (𝓞 K) p π M _ hp hz
  have key : ∀ x : 𝓞 K, π (sgO M K a x) = π (sgO M K b x) := by
    intro x
    have h1 : x - ((π (sgO M K a x)).val : 𝓞 K) ∈ conjI M K (RingHom.ker π) a := by
      simp only [conjI, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rw [hab] at h1
    simp only [conjI, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero] at h1
    exact h1.symm
  have h2 := key (IsCyclotomicExtension.zeta_spec M ℚ K).toInteger
  rw [sgO_apply _ _ _ hz.pow_eq_one, sgO_apply _ _ _ hz.pow_eq_one, map_pow, map_pow] at h2
  exact Units.ext (ZMod.val_injective _ (hπz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2))
end UpperTheory.V.Stick
