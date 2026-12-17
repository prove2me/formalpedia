-- Prove2me | Theorems.hex_09.hex_de.Thm_GlobalTheory_HSAmp_TrBasis_isAlgebraic_trans
-- name    : GlobalTheory.HSAmp.TrBasis.isAlgebraic_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:18:55.797158+00:00
-- url     : https://prove2.me/theorems/09de30a2-fcfb-5c82-b3b8-c818494065ce
-- title:
--   Tr Basis: is Algebraic trans
-- statement:
--   The Tr Basis construction uses the is Algebraic trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisSectionTupleQuotients.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisSectionTupleQuotients.lean#L21-L33

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_5a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisSectionTupleQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.TrBasis
variable {K : Type} [Field K]

theorem GlobalTheory.HSAmp.TrBasis.isAlgebraic_trans [CharZero K] {s t : Set K}
    (ht : Algebra.IsAlgebraic (Algebra.adjoin ℤ t) K)
    (hts : ∀ w ∈ t, IsAlgebraic (Algebra.adjoin ℤ s) w) :
    Algebra.IsAlgebraic (Algebra.adjoin ℤ s) K := by sorry
