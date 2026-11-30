-- Prove2me | Theorems.hex_3f.hex_cc.Thm_GlobalTheory_HermitianFormLinearity_hform_zero_left
-- name    : GlobalTheory.HermitianFormLinearity.hform_zero_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:00:50.506519+00:00
-- url     : https://prove2.me/theorems/3fcc7939-5f45-50b3-b61a-530bcffc9d75
-- title:
--   Hermitian Form Linearity: hform zero left
-- statement:
--   The Hermitian Form Linearity construction uses the hform zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HformSpanEqZero.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HformSpanEqZero.lean#L35-L37

import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_7e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HformSpanEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermitianFormLinearity
open NumberField
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.HermitianFormLinearity.hform_zero_left (J : Matrix (Fin n) (Fin n) E) (y : Fin n → E) :
    Formalism.UG.hform (starRingEnd E) J 0 y = 0 := by sorry
