-- Prove2me | Theorems.hex_2f.hex_e7.Thm_GroundTheory_Automorphic_GL2Classical_gl2WeightChar_cayleyGL2_conj_zero_one
-- name    : GroundTheory.Automorphic.GL2Classical.gl2WeightChar_cayleyGL2_conj_zero_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:58.892419+00:00
-- url     : https://prove2.me/theorems/2fe7d367-28e6-5f3e-ace6-3a97b58942d0
-- title:
--   GL2 Classical: gl2 Weight Char cayley GL2 conj zero one
-- statement:
--   The GL2 Classical construction uses the gl2 Weight Char cayley GL2 conj zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L262-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L262-L266

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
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

theorem GroundTheory.Automorphic.GL2Classical.gl2WeightChar_cayleyGL2_conj_zero_one :
    gl2WeightChar k ((cayleyGL2 : HarishChandra.gl 2) * HarishChandra.E (0, 1) *
      ((cayleyGL2⁻¹ : (HarishChandra.gl 2)ˣ) : HarishChandra.gl 2)) = 0 := by sorry
