-- Prove2me | Theorems.hex_3c.hex_fe.Thm_GlobalTheory_CayleyUnitaryQuotient_quotient_mul
-- name    : GlobalTheory.CayleyUnitaryQuotient.quotient_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:48.646201+00:00
-- url     : https://prove2.me/theorems/3cfef1d5-c9b5-5fe6-85d0-edc8186e6861
-- title:
--   Cayley Unitary Quotient: quotient mul
-- statement:
--   The Cayley Unitary Quotient construction uses the quotient mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyIndependent.lean#L38-L42

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CayleyUnitaryQuotient
variable {n : ℕ}

theorem GlobalTheory.CayleyUnitaryQuotient.quotient_mul {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (P * Qᴴ) * (Q * Pᴴ) = 1 := by sorry
