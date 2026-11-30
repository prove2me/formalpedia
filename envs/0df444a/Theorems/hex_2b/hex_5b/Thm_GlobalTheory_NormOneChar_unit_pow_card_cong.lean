-- Prove2me | Theorems.hex_2b.hex_5b.Thm_GlobalTheory_NormOneChar_unit_pow_card_cong
-- name    : GlobalTheory.NormOneChar.unit_pow_card_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:40.254061+00:00
-- url     : https://prove2.me/theorems/2b5bdd1d-0da0-439b-a5ee-022e055d4e09
-- title:
--   Norm One Char: unit pow card cong
-- statement:
--   The Norm One Char construction uses the unit pow card cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L18-L61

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

theorem GlobalTheory.NormOneChar.unit_pow_card_cong (N : ℕ) (hN : 0 < N) (v : (hatRing F E)ˣ) :
    ∃ w : hatRing F E, (v : hatRing F E) ^ Nat.card (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})ˣ - 1 = N * w := by sorry
