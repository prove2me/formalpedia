-- Prove2me | Theorems.hex_1b.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_finitePart_mem_integralFiniteGL
-- name    : GroundTheory.Automorphic.GL2Classical.finitePart_mem_integralFiniteGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:55.831138+00:00
-- url     : https://prove2.me/theorems/1b9452e4-4a29-577c-8194-dfc2c3e74ae1
-- title:
--   GL2 Classical: finite Part mem integral Finite GL
-- statement:
--   The GL2 Classical construction uses the finite Part mem integral Finite GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L100-L102

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.finitePart_mem_integralFiniteGL {x : AdelicGL ℚ 2} (hx : x ∈ Reduction.maxCompact) :
    (prodEquiv ℚ 2 x).2 ∈ integralFiniteGL ℚ 2 := by sorry
