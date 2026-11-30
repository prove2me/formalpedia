-- Prove2me | Theorems.hex_21.hex_79.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_isKFinite
-- name    : GroundTheory.Automorphic.GL2Classical.IsWeightLevel.isKFinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:56.331127+00:00
-- url     : https://prove2.me/theorems/21790b7f-4937-518e-a555-3cab307899d0
-- title:
--   Is Weight Level: is KFinite
-- statement:
--   The Is Weight Level construction uses the is KFinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L118-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L118-L159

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

theorem GroundTheory.Automorphic.GL2Classical.IsWeightLevel.isKFinite {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ) : IsKFinite φ := by sorry
