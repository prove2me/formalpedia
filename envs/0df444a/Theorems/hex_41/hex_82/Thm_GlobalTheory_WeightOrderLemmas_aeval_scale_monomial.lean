-- Prove2me | Theorems.hex_41.hex_82.Thm_GlobalTheory_WeightOrderLemmas_aeval_scale_monomial
-- name    : GlobalTheory.WeightOrderLemmas.aeval_scale_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:56:23.752148+00:00
-- url     : https://prove2.me/theorems/41824319-fdf2-5486-bba7-d40893a361a8
-- title:
--   Weight Order Lemmas: aeval scale monomial
-- statement:
--   The Weight Order Lemmas construction uses the aeval scale monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L270-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L270-L276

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
variable {σ ρ : Type} [Fintype ρ] [DecidableEq ρ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.aeval_scale_monomial {A : Type} [CommRing A] [Algebra K A] (w : σ → ρ) (t : ρ → A) (x : σ → A)
    (m : σ →₀ ℕ) (c : K) :
    aeval (fun v => t (w v) * x v) (monomial m c) =
      (∏ r, t r ^ (Finsupp.weight (fun v => (Pi.single (w v) 1 : ρ → ℕ)) m r)) * aeval x (monomial m c) := by sorry
