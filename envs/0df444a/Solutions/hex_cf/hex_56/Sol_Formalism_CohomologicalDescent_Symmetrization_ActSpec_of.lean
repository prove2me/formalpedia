-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.ActSpec_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:34:37.692998+00:00
-- url     : https://prove2.me/submissions/83ba8e09-add8-434f-b636-031785bef633

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1f.hex_39.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_action_eq_symMap
import Theorems.hex_aa.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_single_eq_wordProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem toSym_single_aux {kk ι MM : Type} [CommRing kk] [AddCommGroup MM] [Module kk MM]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (g : Fin n → ι) (u : MM) :
    toSym kk (Pi.single g u : (Fin n → ι) → MM) = Pi.single (cont g) u := by
  funext m
  simp only [toSym, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  by_cases h : cont g = m
  · subst h; rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hg; simp at hg
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, Ne.symm h]
    · intro b hb; simp at hb; have : b ≠ g := by rintro rfl; exact h hb
      simp [Pi.single_apply, this]
theorem solution (h3 : MuEquivariant) (h4 : WordSpec) : ActSpec := by
  intro k V P R _ _ _ _ _ _ _ _ S n
  refine ⟨fun m u => ?_, fun z => symmetric_action_eq_symMap h3 S n z⟩
  obtain ⟨g, rfl⟩ := cont_surj_aux m
  rw [← toSym_single_aux (kk := k) g u, symmetric_action_eq_symMap h3, symMap_single_eq_wordProduct,
    (h4 k V P R S n g).1]

