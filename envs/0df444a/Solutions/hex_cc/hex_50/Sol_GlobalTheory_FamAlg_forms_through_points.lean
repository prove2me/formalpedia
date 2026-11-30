-- Prove2me | solution 1 for GlobalTheory.FamAlg.forms_through_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:49:19.16905+00:00
-- url     : https://prove2.me/submissions/60ce450b-ad99-47c3-a66b-4135b6d90844

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_79.hex_39.Thm_GlobalTheory_FamAlg_projective_of_veryDense
import Theorems.hex_7e.hex_67.Thm_GlobalTheory_FamAlg_finrank_forms
import Theorems.hex_27.hex_de.Thm_GlobalTheory_FamAlg_exists_equiv
import Theorems.hex_78.hex_66.Thm_GlobalTheory_FamAlg_homogeneousComponent_mem_vanIdeal
import Theorems.hex_24.hex_d0.Thm_GlobalTheory_FamAlg_ker_ev
import Theorems.hex_53.hex_9d.Thm_GlobalTheory_FamAlg_finrank_part
import Theorems.hex_b0.hex_5e.Thm_GlobalTheory_FamAlg_map_ker_baseChange
import Theorems.hex_43.hex_ee.Thm_GlobalTheory_FamAlg_map_part_baseChange
import Theorems.hex_f4.hex_a0.Thm_GlobalTheory_Semicont_exists_comp_comp_eq_of_projective
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_baseChange_ker_of_comp_comp_eq
import Theorems.hex_d7.hex_c8.Thm_GlobalTheory_exists_retraction_ker_of_generalizedInverse
import Theorems.hex_80.hex_a8.Thm_GlobalTheory_finrank_baseChange_coker_add_finrank_range
import Theorems.hex_75.hex_9d.Thm_GlobalTheory_finrank_tensorProduct_eq_finrank_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsReduced R] (σ Hh : Type) [Finite σ] [Finite Hh] (p : Hh → σ → R) (Q : Polynomial ℚ) (d : ℕ) (P : Set (Ideal R)), VeryDense P → (∀ q ∈ P, ∃ (K : Type) (_ : Field K) (x : R →+* K) (I : Ideal (MvPolynomial σ K)), RingHom.ker x = q ∧ CutBy I Q d (fun h i => x (p h i))) → (∀ e ≥ d, Module.Projective R (↥(MvPolynomial.homogeneousSubmodule σ R e) ⧸ ((vanIdeal d p).restrictScalars R).comap (MvPolynomial.homogeneousSubmodule σ R e).subtype)) ∧ (vanIdeal d p).FG ∧ ∀ (K : Type) [Field K] (x : R →+* K), (vanIdeal d p).map (MvPolynomial.map x) = vanIdeal d (fun h i => x (p h i)) := by
  intro R _ _ σ Hh _ _ p Q d P hP hcut
  have hfin : ∀ e, Module.Finite R (homogeneousSubmodule σ R e) := fun e =>
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ R e)
  have hcoker : Module.Projective R ((Hh → R) ⧸ LinearMap.range (ev d p)) := by
    refine projective_of_veryDense hP _
      ((Nat.card Hh : ℚ) - (Nat.card {u : σ →₀ ℕ | u.degree = d} - Q.eval (d : ℚ))) fun q hq => ?_
    obtain ⟨K, _, x, I, hx, hI⟩ := hcut _ hq
    letI := x.toAlgebra
    classical
    letI := Fintype.ofFinite Hh
    obtain ⟨θ, hθ⟩ := exists_equiv σ R K d
    have h1 := finrank_baseChange_coker_add_finrank_range K (ev d p)
    have h2 := ((ev d p).baseChange K).finrank_range_add_finrank_ker
    have h3 : (finrank K (LinearMap.ker ((ev d p).baseChange K)) : ℚ) = Q.eval (d : ℚ) := by
      rw [← finrank_part hI le_rfl, ← θ.finrank_map_eq, map_ker_baseChange K d p θ hθ]
      rfl
    rw [θ.finrank_eq, finrank_forms] at h2
    rw [(TensorProduct.piScalarRight R K K Hh).finrank_eq, finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card] at h1
    rw [← finrank_tensorProduct_eq_finrank_fiber K q hx.symm, ← h1, ← h2, ← h3]
    push_cast
    ring
  obtain ⟨s, hs⟩ := exists_comp_comp_eq_of_projective (ev d p)
  have hmap : ∀ (K : Type) [Field K] (x : R →+* K),
      (vanIdeal d p).map (MvPolynomial.map x) = vanIdeal d (fun h i => x (p h i)) := by
    intro K _ x
    letI := x.toAlgebra
    obtain ⟨θ, hθ⟩ := exists_equiv σ R K d
    have h1 := map_ker_baseChange K d p θ hθ
    rw [← baseChange_ker_of_comp_comp_eq _ s hs, ker_ev, map_part_baseChange K _ d
      (fun F hF => homogeneousComponent_mem_vanIdeal d p hF d) θ hθ] at h1
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 fun F hF => ?_
      exact (SetLike.ext_iff.1 h1 ⟨map x F, hF.1.map x⟩).1 (Ideal.mem_map_of_mem _ (Ideal.subset_span hF))
    · refine Ideal.span_le.2 fun F hF => ?_
      exact (SetLike.ext_iff.1 h1 ⟨F, hF.1⟩).2 (Ideal.subset_span hF)
  refine ⟨fun e he => ?_, ?_, hmap⟩
  · refine projective_of_veryDense hP _
      ((Nat.card {u : σ →₀ ℕ | u.degree = e} : ℚ) - Q.eval (e : ℚ)) fun q hq => ?_
    obtain ⟨K, _, x, I, hx, hI⟩ := hcut _ hq
    letI := x.toAlgebra
    obtain ⟨θ, hθ⟩ := exists_equiv σ R K e
    have h1 := Submodule.finrank_quotient_add_finrank ((part (vanIdeal d p) e).baseChange K)
    have h3 : (finrank K ((part (vanIdeal d p) e).baseChange K) : ℚ) = Q.eval (e : ℚ) := by
      rw [← finrank_part hI he, ← θ.finrank_map_eq, map_part_baseChange K _ e
        (fun F hF => homogeneousComponent_mem_vanIdeal d p hF e) θ hθ, ← hmap K x]
      rfl
    rw [θ.finrank_eq, finrank_forms, ← (baseChangeQuotEquiv K _).finrank_eq] at h1
    rw [← finrank_tensorProduct_eq_finrank_fiber K q hx.symm, ← h1, ← h3]
    push_cast
    ring
  · obtain ⟨t, ht⟩ := exists_retraction_ker_of_generalizedInverse _ s hs
    have h2 : Module.Finite R (LinearMap.ker (ev d p)) := Module.Finite.of_surjective t
      (Function.RightInverse.surjective (g := (LinearMap.ker (ev d p)).subtype) (LinearMap.congr_fun ht))
    obtain ⟨T, hT⟩ := (Module.Finite.iff_fg.1 h2).map (homogeneousSubmodule σ R d).subtype
    refine ⟨T, le_antisymm (Ideal.span_le.2 fun F hF => ?_) (Ideal.span_le.2 fun F hF => ?_)⟩
    · have : F ∈ (LinearMap.ker (ev d p)).map (homogeneousSubmodule σ R d).subtype :=
        hT ▸ Submodule.subset_span hF
      obtain ⟨G, hG, rfl⟩ := this
      exact (ker_ev d p).le hG
    · have : F ∈ Submodule.span R (T : Set (MvPolynomial σ R)) :=
        hT ▸ ⟨⟨F, hF.1⟩, (ker_ev d p).ge (Ideal.subset_span hF), rfl⟩
      exact Submodule.span_le_restrictScalars R _ _ this
end GlobalTheory.FamAlg
