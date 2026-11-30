-- Prove2me | Theorems.hex_0f.hex_fa.Thm_GlobalTheory_GLq_ZSumOne_zOf_injOn
-- name    : GlobalTheory.GLq.ZSumOne.zOf_injOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:07.799372+00:00
-- url     : https://prove2.me/theorems/0ffa25c5-9f8a-5090-a5c1-5071294a4fed
-- title:
--   ZSum One: z Of inj On
-- statement:
--   The ZSum One construction uses the z Of inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIrrCharactersAndFinsumCentralIdempotentsEq.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIrrCharactersAndFinsumCentralIdempotentsEq.lean#L30-L55

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ZSumOne
open CategoryTheory
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GLq.ZSumOne.zOf_injOn : Set.InjOn (zOf (G := G)) {χ | IsIrr χ} := by sorry
