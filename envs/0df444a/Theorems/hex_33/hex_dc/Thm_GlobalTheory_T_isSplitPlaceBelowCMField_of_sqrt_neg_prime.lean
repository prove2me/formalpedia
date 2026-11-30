-- Prove2me | Theorems.hex_33.hex_dc.Thm_GlobalTheory_T_isSplitPlaceBelowCMField_of_sqrt_neg_prime
-- name    : GlobalTheory.T.isSplitPlaceBelowCMField_of_sqrt_neg_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:07:55.270584+00:00
-- url     : https://prove2.me/theorems/33dc32e0-22ef-5e87-82aa-afca7cd68e4b
-- title:
--   T: is Split Place Below CMField of sqrt neg prime
-- statement:
--   The T construction uses the is Split Place Below CMField of sqrt neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrimeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrimeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrime
import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSplitPlaceBelowCMField_of_sqrt_neg_prime : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (p q : ℕ) (δ : L), 0 < p → δ ^ 2 = -(p : L) → ((8 * q : ℕ) : ℤ) ∣ (p : ℤ) + 1 → ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → GlobalTheory.UnitaryBC.IsSplitAt w := by sorry
