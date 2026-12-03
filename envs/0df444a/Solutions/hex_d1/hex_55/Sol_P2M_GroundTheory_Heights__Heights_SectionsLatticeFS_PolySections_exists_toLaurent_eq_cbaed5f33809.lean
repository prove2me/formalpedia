-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:34:52.484134+00:00
-- url     : https://prove2.me/submissions/c6cc7943-3b75-40eb-9671-7599375beacd

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_ae.hex_4b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_coeff_toLaurent_eq_zero
import Theorems.hex_3e.hex_cf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_coeff_toLaurent_expHom
import Theorems.hex_61.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_expHom_injective
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_76.hex_c7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_sum_expHom
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
  GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra algebraOfOver
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
variable {A : Type u} [CommRing A] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
theorem _root_.solution {n : ℕ} {ℓ : Laurent A N} (hℓ : ∀ j, ℓ ∈ LDeg A {j} (n : ℤ)) :
    ∃ P ∈ grading A N n, toLaurent A N P = ℓ := by
  classical
  have hnn : ∀ m, ℓ.coeff m ≠ 0 → ∀ i, 0 ≤ m i := by
    intro m hm i
    by_cases h : ∃ j, j ≠ i
    · obtain ⟨j, hj⟩ := h
      exact (hℓ j m hm).2 i (by simpa [eq_comm] using hj)
    · push Not at h
      have hs : ∑ j, m j = m i :=
        Finset.sum_eq_single i (fun j _ hj => absurd (h j) hj) (by simp)
      have := (hℓ i m hm).1
      omega
  have hrange : ∀ m, ℓ.coeff m ≠ 0 → m ∈ Set.range (expHom N) := by
    intro m hm
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => (m i).toNat, funext fun i => ?_⟩
    simp [expHom, Int.toNat_of_nonneg (hnn m hm i)]
  let S : Finset (Fin (N + 1) →₀ ℕ) :=
    ℓ.coeff.support.preimage (expHom N) expHom_injective.injOn
  let P : MvPolynomial (Fin (N + 1)) A := ∑ e ∈ S, monomial e (ℓ.coeff (expHom N e))
  have hcoeff : ∀ e, P.coeff e = ℓ.coeff (expHom N e) := by
    intro e
    simp only [P, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · simp only [S, Finset.mem_preimage, Finsupp.mem_support_iff, not_not] at he
      exact he.symm
  refine ⟨P, (mem_homogeneousSubmodule n P).mpr fun e he => ?_, ?_⟩
  · rw [hcoeff] at he
    have h1 := (hℓ 0 _ he).1
    rw [sum_expHom] at h1
    have h2 : e.degree = n := by exact_mod_cast h1
    rw [← h2, Finsupp.degree_eq_weight_one]
    rfl
  · apply AddMonoidAlgebra.coeff_injective
    ext m
    by_cases hm : m ∈ Set.range (expHom N)
    · obtain ⟨e, rfl⟩ := hm
      rw [coeff_toLaurent_expHom, hcoeff]
    · rw [coeff_toLaurent_eq_zero hm]
      by_contra h
      exact hm (hrange m (Ne.symm h))
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
