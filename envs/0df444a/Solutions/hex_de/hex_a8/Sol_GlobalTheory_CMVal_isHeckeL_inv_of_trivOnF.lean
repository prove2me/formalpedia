-- Prove2me | solution 1 for GlobalTheory.CMVal.isHeckeL_inv_of_trivOnF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:50.666617+00:00
-- url     : https://prove2.me/submissions/1f727787-51be-44a0-bbea-1490909fac44

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlace
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_CMVal_InvConj_eulerFactor_inv
import Theorems.hex_0d.hex_43.Thm_Formalism_L2_Host_CT_plMap_plMap_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
noncomputable section
open Formalism.L2.Host.CT GlobalTheory.CMVal.InvConj
namespace GlobalTheory.CMVal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (χ : HChar E)
    (Λ : ℂ → ℂ), TrivOnF χ → IsHeckeL χ Λ → IsHeckeL χ⁻¹ Λ := by
  intro E _ _ _ χ Λ hχ hL
  refine ⟨hL.1, fun s hs => ?_⟩
  let e : HeightOneSpectrum (𝓞 E) ≃ HeightOneSpectrum (𝓞 E) :=
    ⟨plMap conjE, plMap (conjE (E := E)).symm, plMap_symm_plMap conjE, plMap_plMap_symm conjE⟩
  have he : eulerFactor χ⁻¹ s = eulerFactor χ s ∘ e := funext fun P => eulerFactor_inv χ hχ s P
  rw [he, Equiv.hasProd_iff]
  exact hL.2 s hs
end GlobalTheory.CMVal
