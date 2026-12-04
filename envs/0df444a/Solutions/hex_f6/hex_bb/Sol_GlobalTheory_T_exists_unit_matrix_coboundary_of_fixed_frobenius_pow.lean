-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_matrix_coboundary_of_fixed_frobenius_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:10:51.580245+00:00
-- url     : https://prove2.me/submissions/313c2663-2825-4df2-be4e-70d80def1fcf

import Mathlib
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevel
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_f3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevelStatement
import Theorems.hex_56.hex_b7.Thm_GlobalTheory_UnramifiedHilbertNinety_exists_matrix_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (R : Type) [CommRing R] [IsDomain R] [CharP R p] (ρ : G →* (R ≃+* R)) (m : ℕ), 0 < m → Finite (G ⧸ GlobalTheory.UnramifiedCrys.fixer ρ p m) → ∀ (r : ℕ) (M : G →* Matrix (Fin r) (Fin r) R), (∀ g h i j, ρ g (M h i j) = M h i j) → (∀ h i j, M h i j ^ p ^ m = M h i j) → (∀ g ∈ GlobalTheory.UnramifiedCrys.fixer ρ p m, M g = 1) → ∃ W : Matrix (Fin r) (Fin r) R, IsUnit W.det ∧ (∀ i j, W i j ^ p ^ m = W i j) ∧ ∀ g, M g * W.map (ρ g) = W := by
  first | exact @GlobalTheory.UnramifiedHilbertNinety.exists_matrix_coboundary | exact GlobalTheory.UnramifiedHilbertNinety.exists_matrix_coboundary | (intros; apply GlobalTheory.UnramifiedHilbertNinety.exists_matrix_coboundary <;> assumption)
end _root_.GlobalTheory.T
