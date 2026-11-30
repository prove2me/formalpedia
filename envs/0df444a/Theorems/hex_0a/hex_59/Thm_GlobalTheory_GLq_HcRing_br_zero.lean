-- Prove2me | Theorems.hex_0a.hex_59.Thm_GlobalTheory_GLq_HcRing_br_zero
-- name    : GlobalTheory.GLq.HcRing.br_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:10:18.908903+00:00
-- url     : https://prove2.me/theorems/0a591782-f9ab-41e1-aae2-f37d3c40d407
-- title:
--   Hc Ring: br zero
-- statement:
--   The Hc Ring construction uses the br zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionExteriorProductAssocComm.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionExteriorProductAssocComm.lean#L21-L23

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
import Definitions.hex_d9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionExteriorProductAssocComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcRing
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.HcRing.br_zero {a : ℕ} (M : Mt g a) : br 0 a M = M := by sorry
