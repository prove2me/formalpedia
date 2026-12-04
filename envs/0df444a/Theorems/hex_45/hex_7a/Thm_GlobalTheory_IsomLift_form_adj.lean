-- Prove2me | Theorems.hex_45.hex_7a.Thm_GlobalTheory_IsomLift_form_adj
-- name    : GlobalTheory.IsomLift.form_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:30.278521+00:00
-- url     : https://prove2.me/theorems/457a0095-3871-5612-b658-2e7ccab15416
-- title:
--   Isom Lift: form adj
-- statement:
--   The Isom Lift construction uses the form adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L117-L123

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_78.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsomLift
open NumberField Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.IsomLift.form_adj (g : Matrix (Fin n) (Fin n) E) (v w : Fin n → E) :
    ∑ j, IsCMField.complexConj E (v j) * g.mulVec w j =
      ∑ j, IsCMField.complexConj E ((adjM g).mulVec v j) * w j := by sorry
