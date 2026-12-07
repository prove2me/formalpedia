-- Prove2me | Theorems.hex_2c.hex_16.Thm_GlobalTheory_BKGal_ExtClass_lift_phi_sub
-- name    : GlobalTheory.BKGal.ExtClass.lift_phi_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:32.067489+00:00
-- url     : https://prove2.me/theorems/2c16b1a7-3a74-5949-95e1-195bdfd61ceb
-- title:
--   Ext Class: lift phi sub
-- statement:
--   The Ext Class construction uses the lift phi sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineClassFromMonodromyKernelElement.lean#L22-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineClassFromMonodromyKernelElement.lean#L22-L58

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_06.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionLatticeIsCrysTameTypeWithJumpsStatement
import Definitions.hex_3b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleTameDescentGoodLatticeStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHomLiftsBreuilKisinDescentHomStatement
import Definitions.hex_ec.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLatticesStatement
import Definitions.hex_53.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePowStatement
import Definitions.hex_85.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentUnitLatticeDatumStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExactTripleJumpsCharactersLiftStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfPhiModuleExactTripleStatement
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPreimageInvertedPrimeBreuilOfExactTripleStatement
import Definitions.hex_9d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionClassEqLPowSmulGaloisStatement
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineClassFromMonodromyKernelElement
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.ExtClass

theorem GlobalTheory.BKGal.ExtClass.lift_phi_sub {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Algebra O K] [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
    [TameDescentExponentData K l e a] {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {η H : ℕ} {D₀ : BKDat O K l e a ι η H} {D₁ : BKDat O K l e a κ η H}
    {D₂ : BKDat O K l e a μ η H} (F : BKHom D₀ D₁) (G : BKHom D₁ D₂) (hex : IsExactTriple F.toHom G.toHom)
    {x : Vec K a κ} (hx : x ∈ D₁.Minv) (hG : G.app (D₁.phi x - x) = 0) :
    ∃ y ∈ D₀.Y, F.app y = D₁.phi x - x ∧ D₀.Mon y = 0 := by sorry
