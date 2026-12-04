-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.nabla_criterion_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:56.255834+00:00
-- url     : https://prove2.me/submissions/4744934f-a277-4077-829c-c557ec6b08a8

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_30.hex_c8.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_contravariant_iota_holds
import Theorems.hex_11.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_orthogonal_holds
import Theorems.hex_b0.hex_eb.Thm_Formalism_CohomologicalDescent_Symmetrization_content_surjective
import Theorems.hex_4b.hex_ac.Thm_Formalism_CohomologicalDescent_Symmetrization_iota_symMap_holds
import Theorems.hex_aa.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_single_eq_wordProduct
import Theorems.hex_63.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_word_products_of_content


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
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : NablaCriterion := by
  intro O K V P R _ _ _ _ _ _ _ _ _ _ _ _ S B DelL h n z
  constructor
  · intro hv m
    refine ⟨toSym K (AA K S.EW n S.w z) m, ?_, iota_symMap_holds K V P R S n z m⟩
    unfold NablaL
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro x hx
    change B ((toSym K (AA K S.EW n S.w z) m : S.W) : V) (x : V) ∈ (1 : Submodule O K)
    rw [← iota_symMap_holds K V P R S n z m, ← (contravariant_iota_holds K V P R S B h n m x (S.mu n z)).2]
    refine hv _ (Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨m, x, hx, rfl⟩))
  · intro hv
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    have hle : DeltaAll S DelL ≤ (1 : Submodule O K).comap ((B (S.mu n z)).restrictScalars O) := by
      refine iSup_le fun n' => Submodule.span_le.2 ?_
      rintro _ ⟨m, u, hu, rfl⟩
      change B (S.mu n z) (((mfact m : K)⁻¹) • S.Fs m (u : V)) ∈ (1 : Submodule O K)
      by_cases hn : n' = n
      · subst hn
        rw [(contravariant_iota_holds K V P R S B h _ m u (S.mu _ z)).2]
        obtain ⟨u', hu', he⟩ := hv m
        rw [he]
        exact hu' u hu
      · obtain ⟨g, rfl⟩ := content_surjective m
        rw [(word_products_of_content S g).1, ← symMap_single_eq_wordProduct, map_smul,
          depth_orthogonal_holds K V P R S B h n n' (Ne.symm hn), smul_zero]
        exact Submodule.zero_mem _
    exact fun y hy => hle hy
end Formalism.CohomologicalDescent.BinaryFormsExample
