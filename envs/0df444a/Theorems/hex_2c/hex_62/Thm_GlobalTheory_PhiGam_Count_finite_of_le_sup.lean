-- Prove2me | Theorems.hex_2c.hex_62.Thm_GlobalTheory_PhiGam_Count_finite_of_le_sup
-- name    : GlobalTheory.PhiGam.Count.finite_of_le_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:18.944613+00:00
-- url     : https://prove2.me/theorems/2c62b3b3-f853-5700-8ae7-22ce22ee71a6
-- title:
--   Count: finite of le sup
-- statement:
--   The Count construction uses the finite of le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultiplicityLatticeCountRelation.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultiplicityLatticeCountRelation.lean#L23-L36

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_88.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotientStatement
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityLatticeCountRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Count
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]

theorem GlobalTheory.PhiGam.Count.finite_of_le_sup {P Q F : Submodule k U} [FiniteDimensional k F] (h : P ≤ F ⊔ Q) :
    FiniteDimensional k (↥P ⧸ Q.submoduleOf P) := by sorry
