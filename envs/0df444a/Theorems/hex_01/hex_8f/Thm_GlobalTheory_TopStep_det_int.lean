-- Prove2me | Theorems.hex_01.hex_8f.Thm_GlobalTheory_TopStep_det_int
-- name    : GlobalTheory.TopStep.det_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:45:31.503164+00:00
-- url     : https://prove2.me/theorems/018fdd2f-f4ac-526c-af11-ddbdcf98fae9
-- title:
--   Top Step: det int
-- statement:
--   The Top Step construction uses the det int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L60-L70

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}

theorem GlobalTheory.TopStep.det_int {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι E} (h : ∀ i j, IntAt P (A i j)) :
    IntAt P A.det ∧ redP P A.det = (A.map (redP P)).det := by sorry
