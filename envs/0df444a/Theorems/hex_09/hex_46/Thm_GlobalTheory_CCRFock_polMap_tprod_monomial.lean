-- Prove2me | Theorems.hex_09.hex_46.Thm_GlobalTheory_CCRFock_polMap_tprod_monomial
-- name    : GlobalTheory.CCRFock.polMap_tprod_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:04:16.883501+00:00
-- url     : https://prove2.me/theorems/0946d546-d542-5fab-86b1-dfd5deb20f1d
-- title:
--   CCRFock: pol Map tprod monomial
-- statement:
--   The CCRFock construction uses the pol Map tprod monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPolynomialsToProductVariablesInjective.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPolynomialsToProductVariablesInjective.lean#L32-L37

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.polMap_tprod_monomial (W Λ : Type) [Fintype W] [DecidableEq W] (f : W → (Λ →₀ ℕ)) :
    polMap W Λ (PiTensorProduct.tprod ℂ (fun w => (monomial (f w) (1 : ℂ) : MvPolynomial Λ ℂ))) =
      monomial (∑ w, Finsupp.mapDomain (Prod.mk w) (f w)) 1 := by sorry
