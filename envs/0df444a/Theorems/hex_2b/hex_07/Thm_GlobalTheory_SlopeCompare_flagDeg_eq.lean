-- Prove2me | Theorems.hex_2b.hex_07.Thm_GlobalTheory_SlopeCompare_flagDeg_eq
-- name    : GlobalTheory.SlopeCompare.flagDeg_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:10:25.624833+00:00
-- url     : https://prove2.me/theorems/2b077c43-ff26-428d-bc87-8756465d170b
-- title:
--   Slope Compare: flag Deg eq
-- statement:
--   The Slope Compare construction uses the flag Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMeanOfSlopesMean.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMeanOfSlopesMean.lean#L49-L70

import Mathlib
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_23.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EqualVolumeMeanCorrection
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfSlopesMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Formalism.MainNotions.DIV.Align Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.SlopeCompare
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.SlopeCompare.flagDeg_eq (lam : ι → Fin N → ℝ) :
    flagDeg ι N lam = ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) *
      ∏ τ, ∏ i, ∏ j > i, (lam τ i - lam τ j) := by sorry
