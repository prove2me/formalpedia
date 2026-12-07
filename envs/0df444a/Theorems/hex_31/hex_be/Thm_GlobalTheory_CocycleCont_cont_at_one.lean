-- Prove2me | Theorems.hex_31.hex_be.Thm_GlobalTheory_CocycleCont_cont_at_one
-- name    : GlobalTheory.CocycleCont.cont_at_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:27:04.795355+00:00
-- url     : https://prove2.me/theorems/31bed1f7-6db9-5d10-979b-ba044ad1a1ff
-- title:
--   Cocycle Cont: cont at one
-- statement:
--   The Cocycle Cont construction uses the cont at one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisCoboundaryEventuallyMemPrimePowLattice.lean#L137-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisCoboundaryEventuallyMemPrimePowLattice.lean#L137-L154

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallySubMemPow
import Definitions.hex_f6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulEqAcrisLatticeImageStatement
import Definitions.hex_17.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoordAcrisBcrisStatement
import Definitions.hex_00.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisLpowDvdBoundTeichmullerMonoidStatement
import Definitions.hex_fe.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedActionAcrisTensorSubEventuallyLpowStatement
import Definitions.hex_4b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticeSubMemPowSmulEventuallyStatement
import Definitions.hex_1e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowSmulLatticeOfCoordDvdStatement
import Definitions.hex_c5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemGaloisStableLatticeQlStatement
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisCoboundaryEventuallyMemPrimePowLattice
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
open GlobalTheory GlobalTheory.CocycleCont
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Field K] [Algebra ℚ_[l] K] [Algebra O K] [TopologicalSpace K] {G : Type} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 800000

theorem GlobalTheory.CocycleCont.cont_at_one : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (LL : FinExt l) (T : QLat LL) (b : TW (OB l ↥(OL LL)) T) (c : Gl l → T.V), IsCobOf (sQ l) T b c → ∀ m : ℕ, ∀ᶠ g in nhds (1 : Gl l), ∃ x ∈ T.L.T, c g = ((l : ↥LL.1) ^ m) • x := by sorry
