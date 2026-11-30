-- Prove2me | Theorems.hex_2a.hex_ab.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_d10_and_d01_of_fderiv_eq_sum_wedge
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.d10_and_d01_of_fderiv_eq_sum_wedge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:51.15341+00:00
-- url     : https://prove2.me/theorems/2aaba934-bf25-44a7-9d9e-fe42fd80d94c
-- title:
--   Tensorial: d10 and d01 of fderiv eq sum wedge
-- statement:
--   The Tensorial construction uses the d10 and d01 of fderiv eq sum wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L79-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L79-L97

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.d10_and_d01_of_fderiv_eq_sum_wedge (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g))
    (ψ : Fin n → E' →L[ℂ] E) (hAI : ∀ v, A (Complex.I • v) = Complex.I • A v)
    (hAbI : ∀ v, Ab (Complex.I • v) = -Complex.I • Ab v)
    (hR : ∀ w : Pt E' g, fderiv ℝ R P w =
      ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) (w : Pt E' g) :
    d10 R P w = ∑ i, wedge (dt g i) (A (ψ i w.1)) ∧
      d01 R P w = ∑ i, wedge (dtb g i) (Ab (ψ i w.1)) := by sorry
