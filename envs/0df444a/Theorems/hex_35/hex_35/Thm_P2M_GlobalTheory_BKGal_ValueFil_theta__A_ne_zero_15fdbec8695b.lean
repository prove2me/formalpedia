-- Prove2me | Theorems.hex_35.hex_35.Thm_P2M_GlobalTheory_BKGal_ValueFil_theta__A_ne_zero_15fdbec8695b
-- name    : P2M_GlobalTheory_BKGal_ValueFil_theta__A_ne_zero_15fdbec8695b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:37.844916+00:00
-- url     : https://prove2.me/theorems/353574ea-7d44-5635-9ce2-1800b7337e76
-- title:
--   P2 M Global Theory BKGal Value Fil theta  A ne zero 15fdbec8695b: P2 M Global Theory BKGal Value Fil theta  A ne zero 15fdbec8695b
-- statement:
--   The P2 M Global Theory BKGal Value Fil theta  A ne zero 15fdbec8695b construction uses the P2 M Global Theory BKGal Value Fil theta  A ne zero 15fdbec8695b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValueMemFiltrationZeroTame.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValueMemFiltrationZeroTame.lean#L59-L67

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMuPowSmulFrobeniusMemAinfStatement
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValueMemFiltrationZeroTame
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.ValueFil
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_BKGal_ValueFil_theta__A_ne_zero_15fdbec8695b (g : Per.Gq l) {x : Per.Ainf l} (hx : (Per.θ l x : ℂ_[l]) ≠ 0) :
    (Per.θ l (Per.σA g x) : ℂ_[l]) ≠ 0 := by sorry

alias «GlobalTheory».«BKGal».«ValueFil».«theta_σA_ne_zero» := P2M_GlobalTheory_BKGal_ValueFil_theta__A_ne_zero_15fdbec8695b
