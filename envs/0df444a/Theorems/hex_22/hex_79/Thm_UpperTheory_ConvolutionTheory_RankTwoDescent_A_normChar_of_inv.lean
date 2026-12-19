-- Prove2me | Theorems.hex_22.hex_79.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_normChar_of_inv
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.A.normChar_of_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:53:19.1387+00:00
-- url     : https://prove2.me/theorems/22795086-ac5c-52c8-98e6-25ba05abad27
-- title:
--   A: norm Char of inv
-- statement:
--   The A construction uses the norm Char of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L140-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L140-L160

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.A.normChar_of_inv (hE : Module.finrank ℚ E = 2) (ψ : HChar E)
    (h : ∀ (c : E ≃ₐ[ℚ] E) (z : IdeleGroup E), ψ.1 (c • z) = ψ.1 z) :
    ∃ χ : HChar ℚ, ∀ z : IdeleGroup E, ψ.1 z = χ.1 (ideleNorm ℚ E z) := by sorry
