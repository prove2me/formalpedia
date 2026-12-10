-- Prove2me | Theorems.hex_0e.hex_fd.Thm_GlobalTheory_FlagZ_sum_icls_grLine
-- name    : GlobalTheory.FlagZ.sum_icls_grLine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:16:20.63074+00:00
-- url     : https://prove2.me/theorems/0efd1d93-d2f5-56cf-b5eb-c346e7a8a704
-- title:
--   Flag Z: sum icls gr Line
-- statement:
--   The Flag Z construction uses the sum icls gr Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLineShiftCoordinate.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLineShiftCoordinate.lean#L29-L36

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagZ

theorem GlobalTheory.FlagZ.sum_icls_grLine {ι : Type} [Fintype ι] {N : ℕ} (τ : ι) :
    ∑ i : Fin N, (grLine (ι := ι) (N := N) (τ, i)).icls = 0 := by sorry
