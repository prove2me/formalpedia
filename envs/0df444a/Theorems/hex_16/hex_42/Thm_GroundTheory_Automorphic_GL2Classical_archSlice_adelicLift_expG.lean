-- Prove2me | Theorems.hex_16.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_archSlice_adelicLift_expG
-- name    : GroundTheory.Automorphic.GL2Classical.archSlice_adelicLift_expG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:04.1026+00:00
-- url     : https://prove2.me/theorems/16428341-2160-587b-99fc-6442d829e08f
-- title:
--   GL2 Classical: arch Slice adelic Lift exp G
-- statement:
--   The GL2 Classical construction uses the arch Slice adelic Lift exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L115-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L115-L134

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.archSlice_adelicLift_expG {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (g : AdelicGL ℚ 2) (Y : archLie ℚ 2) :
    archSlice (adelicLift N k f) g (1 * (isExpLieAlgebra ℚ 2).expG Y) =
      entryLift k (f ∘ ofComplex) (fun i j =>
        ∑ a, (decompGL N g : Matrix (Fin 2) (Fin 2) ℝ) i a * archLin (NormedSpace.exp ((Y : ArchMatrix ℚ 2))) a j) := by sorry
