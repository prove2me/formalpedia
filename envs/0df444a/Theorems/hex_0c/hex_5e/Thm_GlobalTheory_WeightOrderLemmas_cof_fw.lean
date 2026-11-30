-- Prove2me | Theorems.hex_0c.hex_5e.Thm_GlobalTheory_WeightOrderLemmas_cof_fw
-- name    : GlobalTheory.WeightOrderLemmas.cof_fw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:25.640777+00:00
-- url     : https://prove2.me/theorems/0c5ebc39-df8f-5ed2-a8ba-c38bd7b48533
-- title:
--   Weight Order Lemmas: cof fw
-- statement:
--   The Weight Order Lemmas construction uses the cof fw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1772-L1791
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1772-L1791

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.cof_fw (h : Dw.p + Dw.q ≤ n) (P : MvPolynomial (Lt Ix Dw.p Dw.q n) K) :
    cof Dw pl K n (rename (fw Dw he) P) = aeval (val h (gen K n)) P := by sorry
