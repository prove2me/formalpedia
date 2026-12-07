-- Prove2me | solution 1 for GlobalTheory.SeedExists.exists_seed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:23:53.350484+00:00
-- url     : https://prove2.me/submissions/b85b2e76-eff0-47e1-9694-51c7dd91af69

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_01.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeBasisSpanInvariantsStatement
import Definitions.hex_02.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvertibleInvariantPeriodMatrixBcrisStatement
import Definitions.hex_93.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariantsStatement
import Definitions.hex_73.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWittStatement
import Definitions.hex_59.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPeriodMatrixOverAcrisStatement
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLatticeBasisMemSumDeRhamFiltrationStatement
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusLatticeGeneratorsDdRStatement
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsModificationOfFiltrationStatement
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscPeriodDataOfAcrisPeriodsStatement
import Definitions.hex_21.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineLatticePeriodsOnDisc
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_96.hex_20.Thm_GlobalTheory_T_bcris_periodMatrix_over_acris
import Theorems.hex_9e.hex_48.Thm_GlobalTheory_T_crysLattice_basis_mem_sum_deRham_filtration
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_T_crystallineLatticeDiscPeriodData_of_acris_periods
import Theorems.hex_3e.hex_cf.Thm_GlobalTheory_T_crystallineLattice_basis_span_invariants
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_T_exists_bdRPlus_lattice_generators_ddR
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_T_exists_frobeniusMatrix_crystallineModule_over_witt
import Theorems.hex_71.hex_fd.Thm_GlobalTheory_T_exists_invertible_invariant_periodMatrix_bcris
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_T_exists_modification_of_filtration_alt
import Theorems.hex_56.hex_c2.Thm_GlobalTheory_T_periodRingCore_crystalline_deRham_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.SeedExists
namespace GlobalTheory.SeedExists
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ →
    ∀ (P : LocPrime l) (AI : LocAinf l P), IsStd P AI → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V]
    [IsModuleTopology ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V) (L : Lattice (O := ℤ_[l]) ρ),
    (∀ x, Continuous fun g => ρ g x) → IsCrys (P.PD K) ρ → ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ_[l] ↥L.T),
    Nonempty (Seed bk d (fun g => LinearMap.toMatrix b b (actT L g)) τ) := by
  intro l _ K bk τ hτ P AI hstd V _ _ _ _ _ _ _ ρ L _ hcrys d b
  obtain ⟨T⟩ := hstd
  obtain ⟨C, hC⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI T
  set ρm : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l] := fun g => LinearMap.toMatrix b b (actT L g) with hρm
  have hv0 := GlobalTheory.T.crystallineLattice_basis_span_invariants l K P AI T V ρ L hcrys d b
  obtain ⟨U, U', hUU', hU⟩ := GlobalTheory.T.exists_invertible_invariant_periodMatrix_bcris l K P AI T d ρm hv0
  obtain ⟨hInvB, hInvdR⟩ := GlobalTheory.T.periodRingCore_crystalline_deRham_invariants l P AI T C hC
  obtain ⟨c₁, c₃, F, F', hFF', hF⟩ := GlobalTheory.T.exists_frobeniusMatrix_crystallineModule_over_witt l K bk C hInvB d ρm U U' hUU' hU
  obtain ⟨N₀, hN₀⟩ := GlobalTheory.T.bcris_periodMatrix_over_acris l K P AI T C hC bk d ρm U U' hUU' hU c₁ F hF
  have hv2 := GlobalTheory.T.crysLattice_basis_mem_sum_deRham_filtration l K P AI T V ρ L hcrys d b
  obtain ⟨N, m, k, c, β, hN, hk, hUN, hUc, hβ, hUcβ⟩ :=
    GlobalTheory.T.exists_bdRPlus_lattice_generators_ddR l K P AI T C hC hInvdR d ρm U U' hUU' hU hv2 N₀
  have hUU'ι : U.map C.ι * U'.map C.ι = 1 := by
    rw [← Matrix.map_mul, hUU', Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨c₂, X, X', hXX', hnp, hX, hX'⟩ :=
    GlobalTheory.T.exists_modification_of_filtration_alt l K bk C d (U.map C.ι) (U'.map C.ι) hUU'ι N m k c β hk (fun r s => hUN r s) hUc hβ hUcβ
  obtain ⟨Z, Z', hZ⟩ := hN₀ N hN X X' hX hX'
  exact GlobalTheory.T.crystallineLatticeDiscPeriodData_of_acris_periods l K bk C τ hτ d ρm N c₁ c₂ c₃ F F' X X' hFF' hXX' hnp Z Z' hZ
end GlobalTheory.SeedExists
