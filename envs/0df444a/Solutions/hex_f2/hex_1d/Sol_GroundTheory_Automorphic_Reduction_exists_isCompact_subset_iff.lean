-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_isCompact_subset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:36.71991+00:00
-- url     : https://prove2.me/submissions/760678ed-96d5-40b5-8296-b1a4d2bb1ac6

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_21.hex_b7.Thm_GroundTheory_Automorphic_Reduction_exists_pos_le_height_of_subset
import Theorems.hex_1f.hex_8a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_forall_of_pos_le_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {Y : Set (AdelicGLn.AdelicGL K n)}
    (hY : Y ⊆ (normOneGL K n : Set (AdelicGLn.AdelicGL K n))) :
    (∃ C : Set (AdelicGLn.AdelicGL K n), IsCompact C ∧
      Y ⊆ (AdelicGLn.rationalGL K n : Set (AdelicGLn.AdelicGL K n)) * C) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Y, ∀ x : Fin n → K, x ≠ 0 → ε ≤ height g x := by
  constructor
  · rintro ⟨C, hC, hYC⟩
    obtain ⟨ε, hε, h⟩ := exists_pos_le_height_of_subset hC
    exact ⟨ε, hε, fun g hg => h g (hYC hg)⟩
  · rintro ⟨ε, hε, h⟩
    obtain ⟨C, hC, hC'⟩ := exists_isCompact_forall_of_pos_le_height (K := K) (n := n) hε
    exact ⟨C, hC, fun g hg => hC' g (hY hg) (h g hg)⟩
end GroundTheory.Automorphic.Reduction
