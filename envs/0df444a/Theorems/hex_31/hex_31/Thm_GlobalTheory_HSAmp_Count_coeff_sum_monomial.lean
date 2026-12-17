-- Prove2me | Theorems.hex_31.hex_31.Thm_GlobalTheory_HSAmp_Count_coeff_sum_monomial
-- name    : GlobalTheory.HSAmp.Count.coeff_sum_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:35.640281+00:00
-- url     : https://prove2.me/theorems/31314f2a-0eb3-5022-86e7-955057d187c4
-- title:
--   Count: coeff sum monomial
-- statement:
--   The Count construction uses the coeff sum monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardBoundedHomogeneousIntFormFamilies.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardBoundedHomogeneousIntFormFamilies.lean#L12-L29

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_1f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MonomialCountAndBinomialEstimates
import Definitions.hex_93.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.Count

theorem GlobalTheory.HSAmp.Count.coeff_sum_monomial {D q : ℕ} [Fintype {α : Fin (D + 1) →₀ ℕ // α.degree = q}]
    (g : {α : Fin (D + 1) →₀ ℕ // α.degree = q} → ℤ) (β : Fin (D + 1) →₀ ℕ) :
    coeff β (∑ a, monomial a.1 (g a)) = if h : β.degree = q then g ⟨β, h⟩ else 0 := by sorry
