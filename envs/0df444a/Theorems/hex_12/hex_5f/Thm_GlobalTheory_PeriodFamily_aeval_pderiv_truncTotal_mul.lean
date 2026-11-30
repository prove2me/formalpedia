-- Prove2me | Theorems.hex_12.hex_5f.Thm_GlobalTheory_PeriodFamily_aeval_pderiv_truncTotal_mul
-- name    : GlobalTheory.PeriodFamily.aeval_pderiv_truncTotal_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:02.958319+00:00
-- url     : https://prove2.me/theorems/125f2bff-46fc-525b-b399-8e1e1ff61203
-- title:
--   Period Family: aeval pderiv trunc Total mul
-- statement:
--   The Period Family construction uses the aeval pderiv trunc Total mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorAddSquareZeroNilpotent.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorAddSquareZeroNilpotent.lean#L74-L95

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWordEqCoeff
import Definitions.hex_0f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorAddSquareZeroNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PeriodFamily
variable {I R D : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing D] [Algebra R D]
omit [DecidableEq I]

theorem GlobalTheory.PeriodFamily.aeval_pderiv_truncTotal_mul {J : Ideal D} {N : ℕ} (hJ : J ^ (N + 1) = ⊥) {t : I → D}
    (ht : ∀ i, t i ∈ J) {x : D} (hx : x ∈ J) (F : MvPowerSeries I R) (i : I) :
    MvPolynomial.aeval t (MvPolynomial.pderiv i (MvPowerSeries.truncTotal (N + 1) F)) * x =
      MvPolynomial.aeval t (MvPowerSeries.truncTotal (N + 1) (MvPowerSeries.pderiv R i F)) * x := by sorry
