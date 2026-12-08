-- Prove2me | Theorems.hex_15.hex_3b.Thm_GlobalTheory_hasSum_fin_prod_pow_div_factorial_exp
-- name    : GlobalTheory.hasSum_fin_prod_pow_div_factorial_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:42:24.302657+00:00
-- url     : https://prove2.me/theorems/153b64ab-5539-51a8-bf5a-b55fce3cc103
-- title:
--   Global Theory: has Sum fin prod pow div factorial exp
-- statement:
--   The Global Theory construction uses the has Sum fin prod pow div factorial exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumFinsuppProdPowDivFactorialExp.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumFinsuppProdPowDivFactorialExp.lean#L16-L40

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumFinsuppProdPowDivFactorialExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
open GlobalTheory

theorem GlobalTheory.hasSum_fin_prod_pow_div_factorial_exp : ∀ (n : ℕ) (x : Fin n → ℂ),
    HasSum (fun f : Fin n → ℕ => ∏ k, x k ^ f k / ((f k).factorial : ℂ))
      (Complex.exp (∑ k, x k)) := by sorry
