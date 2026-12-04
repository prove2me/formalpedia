-- Prove2me | Theorems.hex_07.hex_99.Thm_GlobalTheory_PSer_iterate_phiB_algebraMap_mul
-- name    : GlobalTheory.PSer.iterate_phiB_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:57.916512+00:00
-- url     : https://prove2.me/theorems/079952dc-09d8-54c0-a754-e939c5d529c4
-- title:
--   PSer: iterate phi B algebra Map mul
-- statement:
--   The PSer construction uses the iterate phi B algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisPlusSeriesWithThetaResidues.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisPlusSeriesWithThetaResidues.lean#L36-L41

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFiltrationAcrisStatement
import Definitions.hex_07.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisPhiPowEigenvectorDoubleSeriesStatement
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusDoubleSeriesHasSumAndNormBoundsStatement
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLawsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisPlusSeriesWithThetaResidues
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PSer TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.iterate_phiB_algebraMap_mul (l : ℕ) [Fact l.Prime] (P : LocPrime l) (c : ℚ_[l]) (j : ℕ)
    (x : P.R.B) : P.φB^[j] (algebraMap ℚ_[l] P.R.B c * x) = algebraMap ℚ_[l] P.R.B c * P.φB^[j] x := by sorry
