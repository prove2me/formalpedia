-- Prove2me | solution 1 for GlobalTheory.NgalFil.ENStable_and_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:21:40.085637+00:00
-- url     : https://prove2.me/submissions/b02b8e24-80ec-40ba-9ae8-68f6dd5d86c9

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_ab.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyOperatorMapsIntoCompletionStatement
import Definitions.hex_cc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltrationJumpsBreuilKisinSubsetGaloisJumpsStatement
import Definitions.hex_21.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeStableAndHodgeTateJumps
import Theorems.hex_e4.hex_44.Thm_GlobalTheory_T_filtration_jumps_breuilKisin_subset_galoisJumps
import Theorems.hex_6d.hex_44.Thm_GlobalTheory_T_monodromyOperator_maps_into_completion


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
open GlobalTheory GlobalTheory.NgalFil
namespace GlobalTheory.NgalFil
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a], l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (T : QLat LL) (I : Ident (thetaW a LL) ϖ P T) (jB : (ι → OB l ↥(OL LL)) ≃ₗ[OB l ↥(OL LL)] TW (OB l ↥(OL LL)) T) (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → IsCrisCmp I jB → IsHoriz (thetaW a LL) ϖ (sQ l) P jB → (∀ m ∈ P.M, P.EN m ∈ P.Man) ∧ ∀ U : Set ℤ, (∀ τ, JumpsInV (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ τ U) → P.jumps ⊆ U := by
  intro hB l _ a e _ _ ϖ LL _ _ hl ι _ _ P T I jB Pl AI hS hC hH
  have h1 := GlobalTheory.T.monodromyOperator_maps_into_completion hB l a e ϖ LL hl ι P T I jB Pl AI hS hC hH
  exact ⟨h1, GlobalTheory.T.filtration_jumps_breuilKisin_subset_galoisJumps hB l a e ϖ LL hl ι P T I jB Pl AI hS hC hH h1⟩
end GlobalTheory.NgalFil
