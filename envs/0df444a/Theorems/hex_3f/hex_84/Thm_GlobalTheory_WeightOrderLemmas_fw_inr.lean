-- Prove2me | Theorems.hex_3f.hex_84.Thm_GlobalTheory_WeightOrderLemmas_fw_inr
-- name    : GlobalTheory.WeightOrderLemmas.fw_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:52.400612+00:00
-- url     : https://prove2.me/theorems/3f841528-c770-5b23-afc6-6c4c42b32a73
-- title:
--   Weight Order Lemmas: fw inr
-- statement:
--   The Weight Order Lemmas construction uses the fw inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1744-L1745
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1744-L1745

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he

theorem GlobalTheory.WeightOrderLemmas.fw_inr (t : Ix) (i : Fin Dw.q) (b : Fin n) :
    fw Dw he ((t, Sum.inr i), b) = ⟨ComplexEmbedding.conjugate (pl t), Fin.cast (mult_conj Dw he _).symm i, b⟩ := by sorry
