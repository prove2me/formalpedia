-- Prove2me | Theorems.hex_22.hex_a2.Thm_GlobalTheory_PSer_iterate_phiB_eB_symm
-- name    : GlobalTheory.PSer.iterate_phiB_eB_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:31.124715+00:00
-- url     : https://prove2.me/theorems/22a29ea7-bba7-5cb3-86f0-982268110926
-- title:
--   PSer: iterate phi B e B symm
-- statement:
--   The PSer construction uses the iterate phi B e B symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisPlusSeriesWithThetaResidues.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisPlusSeriesWithThetaResidues.lean#L20-L34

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

theorem GlobalTheory.PSer.iterate_phiB_eB_symm (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (j : ℕ) (a : Formalism.Per.Acris l) :
    P.φB^[j] (T.eB.symm (algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) a)) =
      T.eB.symm (algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l)
        ((GlobalTheory.MemLoc.phiA l)^[j] a)) := by sorry
