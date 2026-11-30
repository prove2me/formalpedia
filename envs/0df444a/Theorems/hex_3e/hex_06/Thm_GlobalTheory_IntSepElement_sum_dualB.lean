-- Prove2me | Theorems.hex_3e.hex_06.Thm_GlobalTheory_IntSepElement_sum_dualB
-- name    : GlobalTheory.IntSepElement.sum_dualB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:58.290206+00:00
-- url     : https://prove2.me/theorems/3e06c475-79c2-569d-aa6b-4143926caac7
-- title:
--   Int Sep Element: sum dual B
-- statement:
--   The Int Sep Element construction uses the sum dual B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L18-L23

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.IntSepElement
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.IntSepElement.sum_dualB (z : E) :
    ∑ i, Algebra.trace ℚ E (z * integralBasis E i) • dualB E i = z := by sorry
