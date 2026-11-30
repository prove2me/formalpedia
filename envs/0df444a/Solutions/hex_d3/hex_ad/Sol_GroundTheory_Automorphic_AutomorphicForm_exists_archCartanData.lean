-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_archCartanData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:19:05.848345+00:00
-- url     : https://prove2.me/submissions/258e295e-6d7c-4162-a413-ca66913ec0ba

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_0b.hex_63.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_symm
import Theorems.hex_c3.hex_b2.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_lie
import Theorems.hex_5c.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archSkew
import Theorems.hex_78.hex_b6.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archCartanBasis
import Theorems.hex_18.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_expG_mem_archCompact_of_skew
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
variable (K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra) (ε : Fin d → ℝ)
      (B : LinearMap.BilinForm ℝ (isExpLieAlgebra K n).lieSubalgebra),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i j, B (b i) (b j) = if i = j then ε i else 0) ∧
      (∀ X Y : (isExpLieAlgebra K n).lieSubalgebra, B X Y = B Y X) ∧
      (∀ X Y Z : (isExpLieAlgebra K n).lieSubalgebra, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆) ∧
      ∀ i, ε i = -1 → ∀ t : ℝ,
        (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (b i)) ∈ archCompact K n := by
  obtain ⟨d, b, ε, hε, horth, hskew⟩ := exists_archCartanBasis (K := K) (n := n)
  refine ⟨d, b, ε, archTraceForm K n, hε, horth, archTraceForm_symm, archTraceForm_lie,
    fun i hi t => expG_mem_archCompact_of_skew _ ?_⟩
  have h := hskew i hi
  rw [mem_archSkew] at h
  show (t • mat (b i : ArchMatrix K n))ᴴ = -(t • mat (b i : ArchMatrix K n))
  rw [conjTranspose_smul, star_trivial, h, smul_neg]
end GroundTheory.Automorphic.AutomorphicForm
