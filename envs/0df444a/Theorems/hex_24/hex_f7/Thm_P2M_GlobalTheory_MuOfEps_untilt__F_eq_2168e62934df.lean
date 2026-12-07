-- Prove2me | Theorems.hex_24.hex_f7.Thm_P2M_GlobalTheory_MuOfEps_untilt__F_eq_2168e62934df
-- name    : P2M_GlobalTheory_MuOfEps_untilt__F_eq_2168e62934df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:49.51668+00:00
-- url     : https://prove2.me/theorems/24f722dc-3aa5-5fba-9a79-7a468a2a8796
-- title:
--   P2 M Global Theory Mu Of Eps untilt  F eq 2168e62934df: P2 M Global Theory Mu Of Eps untilt  F eq 2168e62934df
-- statement:
--   The P2 M Global Theory Mu Of Eps untilt  F eq 2168e62934df construction uses the P2 M Global Theory Mu Of Eps untilt  F eq 2168e62934df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerSubOneAinfPropertiesCompatibleRoots.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerSubOneAinfPropertiesCompatibleRoots.lean#L84-L85

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_69.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorDvdOfSaturatedIdealStatement
import Definitions.hex_a6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishingStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_bf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRoots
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
open GlobalTheory GlobalTheory.MuOfEps
variable {l : ℕ} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_MuOfEps_untilt__F_eq_2168e62934df {x : OCb l} (hx : x.untilt = 1) (g : GQ l) : (Per.σF g x).untilt = 1 := by sorry

alias «GlobalTheory».«MuOfEps».«untilt_σF_eq» := P2M_GlobalTheory_MuOfEps_untilt__F_eq_2168e62934df
