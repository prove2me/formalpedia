-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.nabla_criterion_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:24:23.047895+00:00
-- url     : https://prove2.me/submissions/1744f256-c4b1-4e36-be62-33390ca346ba

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_4b.hex_ac.Thm_Formalism_CohomologicalDescent_Symmetrization_iota_symMap_holds
import Theorems.hex_aa.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_single_eq_wordProduct
import Theorems.hex_19.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_word_specification_holds
import Theorems.hex_30.hex_c8.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_contravariant_iota_holds
import Theorems.hex_11.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_orthogonal_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem solution : NablaCriterion := by
  intro O K V P R _ _ _ _ _ _ _ _ _ _ _ _ S B DelL hB n z
  constructor
  · intro hz m
    refine ⟨toSym K (AA K S.EW n S.w z) m, ?_, Symmetrization.iota_symMap_holds K V P R S n z m⟩
    intro y hy
    show B ((toSym K (AA K S.EW n S.w z) m : S.W) : V) (y : V) ∈ (1 : Submodule O K)
    rw [← Symmetrization.iota_symMap_holds K V P R S n z m,
      ← (contravariant_iota_holds K V P R S B hB n m (y : V) (S.mu n z)).2]
    exact hz _ (Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨m, y, hy, rfl⟩))
  · intro h y hy
    refine Submodule.iSup_induction (fun n' => S.DeltaN n' DelL)
      (motive := fun y => B (S.mu n z) y ∈ (1 : Submodule O K)) hy (fun n' y hy => ?_)
      (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    refine Submodule.span_induction (p := fun y _ => B (S.mu n z) y ∈ (1 : Submodule O K)) ?_
      (by rw [map_zero]; exact zero_mem _) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x _ hx => by
        rw [← algebraMap_smul K r x, map_smul, smul_eq_mul, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r hx) hy
    rintro _ ⟨m, u, hu, rfl⟩
    by_cases hn : n' = n
    · subst hn
      rw [(contravariant_iota_holds K V P R S B hB n' m (u : V) (S.mu n' z)).2]
      obtain ⟨u', hu', he⟩ := h m
      rw [he]
      exact hu' u hu
    · obtain ⟨g, rfl⟩ := cont_surj_aux m
      rw [(Symmetrization.word_specification_holds K V P R S n' g).1,
        ← Symmetrization.symMap_single_eq_wordProduct, map_smul,
        depth_orthogonal_holds K V P R S B hB n n' (Ne.symm hn) z _, smul_zero]
      exact zero_mem _

