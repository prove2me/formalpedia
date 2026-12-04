-- Prove2me | Theorems.hex_26.hex_d1.Thm_GroundTheory_Automorphic_GL2Classical_finRightRep_eq_of_mem_invariants
-- name    : GroundTheory.Automorphic.GL2Classical.finRightRep_eq_of_mem_invariants
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:51:03.939475+00:00
-- url     : https://prove2.me/theorems/26d10bf3-3a80-5844-8541-938694292c1c
-- title:
--   GL2 Classical: fin Right Rep eq of mem invariants
-- statement:
--   The GL2 Classical construction uses the fin Right Rep eq of mem invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L90-L93

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GL2Classical.finRightRep_eq_of_mem_invariants {ψ : cuspForms ℚ 2}
    (hψ : ψ ∈ Representation.invariants ((finRepCusp ℚ 2).comp (Gamma0Level N).subtype)) :
    ∀ u ∈ Gamma0Level N, finRightRep u (ψ : AdelicGL ℚ 2 → ℂ) = ψ := by sorry
