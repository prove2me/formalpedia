-- Prove2me | Theorems.hex_04.hex_25.Thm_GlobalTheory_NormOneChar_pow_mem_ratOne_sup_congOne
-- name    : GlobalTheory.NormOneChar.pow_mem_ratOne_sup_congOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:23.497075+00:00
-- url     : https://prove2.me/theorems/04256630-ef8e-5b76-9a32-ffe03c91b691
-- title:
--   Norm One Char: pow mem rat One sup cong One
-- statement:
--   The Norm One Char construction uses the pow mem rat One sup cong One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L65-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L65-L107

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowMemRatOneSupCongOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.CharFin
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (c : E ≃ₐ[F] E)

theorem GlobalTheory.NormOneChar.pow_mem_ratOne_sup_congOne (hc : ∀ y, c (c y) = y) (N : ℕ) (hN : 0 < N) (x : (RA F E)ˣ)
    (hx : (x : RA F E) * bar c x = 1) :
    x ^ (2 * classNumber E * Nat.card (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})ˣ) ∈ ratOne c ⊔ congOne c N := by sorry
