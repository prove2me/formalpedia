-- Prove2me | solution 1 for GlobalTheory.UnramifiedRep.exists_fixer_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:10:52.849184+00:00
-- url     : https://prove2.me/submissions/aba922e5-6284-4b39-9d43-552173d20756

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
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_UnramifiedRep_exists_fixer_subset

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
omit [CharP R p]
namespace GlobalTheory.UnramifiedRep
theorem _root_.solution
    (hopen : ∀ (y : R) (m : ℕ), 0 < m → y ^ p ^ m = y → ∀ᶠ g in 𝓝 (1 : G), ρ g y = y)
    {r : ℕ} (M : G → Matrix (Fin r) (Fin r) ℤ_[p]) (hM : Continuous M)
    (hJ : ∀ g, (∀ m, 0 < m → g ∈ fixer ρ p m) → M g = 1) (k : ℕ) :
    ∃ m, 0 < m ∧ ∀ g ∈ fixer ρ p m, ∀ i j, (p : ℤ_[p]) ^ k ∣ (M g - 1) i j := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := by
    have := hp.out.pos
    positivity
  obtain ⟨m, hm, h⟩ := exists_fixer_subset ρ hopen
    (⋂ i, ⋂ j, {g | ‖(M g - 1) i j‖ < (p : ℝ) ^ (-(k : ℤ))})
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hM.sub continuous_const).matrix_elem i j).norm continuous_const)
    (fun g hg => Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => by
      change ‖(M g - 1) i j‖ < _
      rw [hJ g hg, sub_self, Matrix.zero_apply, norm_zero]
      exact hpos)
  refine ⟨m, hm, fun g hg i j => ?_⟩
  have h1 := Set.mem_iInter.1 (Set.mem_iInter.1 (h g hg) i) j
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (le_of_lt h1))
end GlobalTheory.UnramifiedRep
