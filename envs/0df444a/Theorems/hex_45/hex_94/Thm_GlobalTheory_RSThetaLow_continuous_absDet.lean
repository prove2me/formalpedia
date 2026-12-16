-- Prove2me | Theorems.hex_45.hex_94.Thm_GlobalTheory_RSThetaLow_continuous_absDet
-- name    : GlobalTheory.RSThetaLow.continuous_absDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:30:52.987952+00:00
-- url     : https://prove2.me/theorems/4594e3d8-f2e5-5029-8ad1-2f31bee2f700
-- title:
--   RSTheta Low: continuous abs Det
-- statement:
--   The RSTheta Low construction uses the continuous abs Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L28-L29

import Mathlib
import Definitions.hex_fa.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableInfMeasure
import Definitions.hex_65.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomainStatement
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamilyStatement
import Definitions.hex_a2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNonzeroRationalVectorLeShortestVectorStatement
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOneStatement
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
import Theorems.hex_18.hex_1c.Thm_GlobalTheory_GLParametrix_continuous_absDet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_36.hex_2b.Thm_GlobalTheory_RSTheta_continuous_absDet
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_RegSW_continuous_absDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology GroundTheory.Automorphic.GJMatrix
open GlobalTheory GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSThetaLow.continuous_absDet : Continuous fun g : GA E a => (ideleModule E (GeneralLinearGroup.det g) : ℝ) := by sorry
