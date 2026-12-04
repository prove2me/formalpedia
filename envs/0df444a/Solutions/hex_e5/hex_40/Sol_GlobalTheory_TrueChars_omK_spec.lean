-- Prove2me | solution 1 for GlobalTheory.TrueChars.omK_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:46:20.638388+00:00
-- url     : https://prove2.me/submissions/b55cca0f-b355-43c7-836d-ef0b9322cfbb

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_TrueChars_liftHom_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {K : Type} [Field K] (σ : K →+* ℂ) {p : ℕ} (hp : p.Prime)
  (hr : ∀ z : ℂ, z ^ (p * (p - 1)) = 1 → ∃ y, σ y = z)
namespace GlobalTheory.TrueChars
theorem _root_.solution (om : (ZMod p)ˣ →* ℂˣ) (a : (ZMod p)ˣ) : σ (omK σ hp hr om a : K) = (om a : ℂ) :=
  liftHom_spec σ _ _ a
end GlobalTheory.TrueChars
