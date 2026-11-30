-- Prove2me | Theorems.hex_23.hex_b2.Thm_GroundTheory_Automorphic_GL2Classical_norm_det_fin_two_le
-- name    : GroundTheory.Automorphic.GL2Classical.norm_det_fin_two_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:08.493136+00:00
-- url     : https://prove2.me/theorems/23b2af7d-8b43-4722-aac1-faddaa4b653f
-- title:
--   GL2 Classical: norm det fin two le
-- statement:
--   The GL2 Classical construction uses the norm det fin two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L64-L73

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GL2Classical.norm_det_fin_two_le {E : Type*} [NormedField E] (M : Matrix (Fin 2) (Fin 2) E) {m : ℝ}
    (hM : ∀ i j, ‖M i j‖ ≤ m) : ‖M.det‖ ≤ 2 * m ^ 2 := by sorry
