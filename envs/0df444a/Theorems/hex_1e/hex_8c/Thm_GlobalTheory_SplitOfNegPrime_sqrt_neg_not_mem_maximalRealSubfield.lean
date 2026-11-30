-- Prove2me | Theorems.hex_1e.hex_8c.Thm_GlobalTheory_SplitOfNegPrime_sqrt_neg_not_mem_maximalRealSubfield
-- name    : GlobalTheory.SplitOfNegPrime.sqrt_neg_not_mem_maximalRealSubfield
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:09:32.208783+00:00
-- url     : https://prove2.me/theorems/1e8c502c-1e9a-5335-aebd-e954be2fee40
-- title:
--   Split Of Neg Prime: sqrt neg not mem maximal Real Subfield
-- statement:
--   The Split Of Neg Prime construction uses the sqrt neg not mem maximal Real Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrime.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrime.lean#L9-L19

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SplitOfNegPrime

theorem GlobalTheory.SplitOfNegPrime.sqrt_neg_not_mem_maximalRealSubfield (L : Type) [Field L] [NumberField L] [IsCMField L]
    (p : ℕ) (δ : L) (hp : 0 < p) (hδ : δ ^ 2 = -(p : L)) : δ ∉ maximalRealSubfield L := by sorry
