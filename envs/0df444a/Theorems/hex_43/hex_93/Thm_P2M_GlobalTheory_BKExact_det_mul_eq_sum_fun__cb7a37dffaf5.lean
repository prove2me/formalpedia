-- Prove2me | Theorems.hex_43.hex_93.Thm_P2M_GlobalTheory_BKExact_det_mul_eq_sum_fun__cb7a37dffaf5
-- name    : P2M_GlobalTheory_BKExact_det_mul_eq_sum_fun__cb7a37dffaf5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:04:34.260481+00:00
-- url     : https://prove2.me/theorems/43939b54-377a-5acd-bc6c-55f9a2b71b2f
-- title:
--   P2 M Global Theory BKExact det mul eq sum fun  cb7a37dffaf5: P2 M Global Theory BKExact det mul eq sum fun  cb7a37dffaf5
-- statement:
--   The P2 M Global Theory BKExact det mul eq sum fun  cb7a37dffaf5 construction uses the P2 M Global Theory BKExact det mul eq sum fun  cb7a37dffaf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L17-L24

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthCokerOfSurjectiveModUniformizerStatement
import Definitions.hex_d1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffWittTiltRelationStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiModuleHomShortExactSplitWittTiltStatement
import Definitions.hex_75.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSettingGroupActionCompatStatement
import Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKExact

theorem P2M_GlobalTheory_BKExact_det_mul_eq_sum_fun__cb7a37dffaf5 {R : Type*} [CommRing R] {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [DecidableEq m] (A : Matrix ι m R) (B : Matrix m ι R) :
    (A * B).det = ∑ f : ι → m, (∏ β, B (f β) β) * (A.submatrix id f).det := by sorry

alias «GlobalTheory».«BKExact».«det_mul_eq_sum_fun'» := P2M_GlobalTheory_BKExact_det_mul_eq_sum_fun__cb7a37dffaf5
