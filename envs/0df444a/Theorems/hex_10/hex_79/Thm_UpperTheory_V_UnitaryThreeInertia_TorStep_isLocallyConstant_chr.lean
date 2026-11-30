-- Prove2me | Theorems.hex_10.hex_79.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isLocallyConstant_chr
-- name    : UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_chr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:12:11.564757+00:00
-- url     : https://prove2.me/theorems/10795cc6-f6b2-5db4-92ce-11995c49f651
-- title:
--   Tor Step: is Locally Constant chr
-- statement:
--   The Tor Step construction uses the is Locally Constant chr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L171-L186

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep

theorem UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_chr {O D : Type} [CommRing O] [IsLocalRing O] [Group D] [TopologicalSpace D] (Ψ : D →* Oˣ)
    (hΨ : ∀ n : ℕ, IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal O ^ n) (Ψ g : O))
    (A : Type) [CommRing A] [Algebra O A] [IsCO O A] [Finite A] : IsLocallyConstant (chr Ψ A) := by sorry
