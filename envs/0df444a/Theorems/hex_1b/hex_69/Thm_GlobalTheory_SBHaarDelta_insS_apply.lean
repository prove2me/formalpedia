-- Prove2me | Theorems.hex_1b.hex_69.Thm_GlobalTheory_SBHaarDelta_insS_apply
-- name    : GlobalTheory.SBHaarDelta.insS_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:02:07.763701+00:00
-- url     : https://prove2.me/theorems/1b69eef4-f91e-5a3c-b87e-1a1b22bd2e33
-- title:
--   SBHaar Delta: ins S apply
-- statement:
--   The SBHaar Delta construction uses the ins S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L212-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L212-L217

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology
variable {R : Type} {a b : ℕ}

theorem GlobalTheory.SBHaarDelta.insS_apply [Zero R] (r : Fin (a + (b + 2)) → R) (c : Fin b → R) (i : Fin (b + 2)) (j : Fin (a + (b + 2))) :
    insS (0 : Matrix (Fin b) (Fin (a + b)) R) r c 0 i j =
      if i.1 = b + 1 then r j else if h : i.1 ≠ 0 ∧ i.1 ≠ b + 1 ∧ j.1 = a + b + 1 then
        c ⟨i.1 - 1, by have := i.2; omega⟩ else 0 := by sorry
