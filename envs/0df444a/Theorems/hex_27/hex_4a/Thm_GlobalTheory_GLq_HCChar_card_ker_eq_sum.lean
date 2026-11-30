-- Prove2me | Theorems.hex_27.hex_4a.Thm_GlobalTheory_GLq_HCChar_card_ker_eq_sum
-- name    : GlobalTheory.GLq.HCChar.card_ker_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:10.78713+00:00
-- url     : https://prove2.me/theorems/274abda8-8cc0-41b5-91d2-b2c0e3a4e33d
-- title:
--   HCChar: card ker eq sum
-- statement:
--   The HCChar construction uses the card ker eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionCharacterRestrictionDecomp.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionCharacterRestrictionDecomp.lean#L28-L31

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharTraceOfMul
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProdStatement
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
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
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCChar

theorem GlobalTheory.GLq.HCChar.card_ker_eq_sum {P M : Type} [Group P] [Fintype P] [Group M] (π : P →* M) :
    (Nat.card π.ker : ℂ) = ∑ p : P, if π p = 1 then (1 : ℂ) else 0 := by sorry
