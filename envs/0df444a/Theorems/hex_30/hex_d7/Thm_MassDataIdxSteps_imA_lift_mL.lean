-- Prove2me | Theorems.hex_30.hex_d7.Thm_MassDataIdxSteps_imA_lift_mL
-- name    : MassDataIdxSteps.imA_lift_mL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:11:10.519986+00:00
-- url     : https://prove2.me/theorems/30d75fa5-cb79-53a1-8da6-42a72493791a
-- title:
--   Mass Data Idx Steps: im A lift m L
-- statement:
--   The Mass Data Idx Steps construction uses the im A lift m L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L13-L33

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem MassDataIdxSteps.imA_lift_mL (p : TypX X) (m : ℕ) {u : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E}
    (hu : u ∈ Ideal.span {((m : ℕ) : p.1.adicCompletionIntegers X.B.I.F)} •
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))) :
    ∃ A ∈ mL X.B.I m, PI.FinKW.vecV X.B.I p.1 A = u ∧ ∀ v, v ≠ p.1 → PI.FinKW.vecV X.B.I v A = 0 := by sorry
