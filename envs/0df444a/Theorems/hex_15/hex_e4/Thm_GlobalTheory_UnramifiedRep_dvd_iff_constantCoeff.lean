-- Prove2me | Theorems.hex_15.hex_e4.Thm_GlobalTheory_UnramifiedRep_dvd_iff_constantCoeff
-- name    : GlobalTheory.UnramifiedRep.dvd_iff_constantCoeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:25:32.947461+00:00
-- url     : https://prove2.me/theorems/15e4fb6b-3fbb-5d11-9b47-aa7ec21c2142
-- title:
--   Unramified Rep: dvd iff constant Coeff
-- statement:
--   The Unramified Rep construction uses the dvd iff constant Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIsCrysAndJumpEqZero.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIsCrysAndJumpEqZero.lean#L77-L80

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_f3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevelStatement
import Definitions.hex_52.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorTraceOneFiniteLevelStatement
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantMatrixLiftOfAdicCompleteStatement
import Definitions.hex_92.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfSplitStatement
import Definitions.hex_a6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparisonStatement
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct GlobalTheory.UnramifiedCrys GlobalTheory.Cyc
open scoped Topology
open GlobalTheory GlobalTheory.UnramifiedRep
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] {R : Type} [CommRing R] (ρ : G →* (R ≃+* R))
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsDomain R] [CharP R p]
variable [PerfectRing R p]
omit [IsDomain R]

theorem GlobalTheory.UnramifiedRep.dvd_iff_constantCoeff (x : WittVector p R) :
    (p : WittVector p R) ∣ x ↔ WittVector.constantCoeff x = 0 := by sorry
