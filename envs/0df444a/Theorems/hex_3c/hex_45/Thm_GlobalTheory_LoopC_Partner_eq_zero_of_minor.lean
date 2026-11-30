-- Prove2me | Theorems.hex_3c.hex_45.Thm_GlobalTheory_LoopC_Partner_eq_zero_of_minor
-- name    : GlobalTheory.LoopC.Partner.eq_zero_of_minor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:37:42.262033+00:00
-- url     : https://prove2.me/theorems/3c453e88-b846-5679-866f-c69b69da0d3e
-- title:
--   Partner: eq zero of minor
-- statement:
--   The Partner construction uses the eq zero of minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L33-L47

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Matrix
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.LoopC.Partner.eq_zero_of_minor (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (b : Fin (r + 1) → E)
    (h : Z *ᵥ b = 0) (hb : b (Fin.last r) = 0)
    (hZ : Z.det ≠ 0 ∨ (Z.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) : b = 0 := by sorry
