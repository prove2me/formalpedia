-- Prove2me | Theorems.hex_1f.hex_29.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_norm_apply_realEmb_mul_kGL_mul_finEmb
-- name    : GroundTheory.Automorphic.GL2Classical.IsWeightLevel.norm_apply_realEmb_mul_kGL_mul_finEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.138133+00:00
-- url     : https://prove2.me/theorems/1f298a8c-3856-565f-8b0c-278bf70003e9
-- title:
--   Is Weight Level: norm apply real Emb mul k GL mul fin Emb
-- statement:
--   The Is Weight Level construction uses the norm apply real Emb mul k GL mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L190-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L190-L197

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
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
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.IsWeightLevel.norm_apply_realEmb_mul_kGL_mul_finEmb {φ : AdelicGL ℚ 2 → ℂ}
    (hφ : IsWeightLevel N k φ) (X : GL (Fin 2) ℝ) {w : ℂ} (hw : w ≠ 0) (c : FiniteAdelicGL ℚ 2) :
    ‖φ (realEmb (X * kGL w hw) * finEmb ℚ 2 c)‖ = ‖φ (realEmb X * finEmb ℚ 2 c)‖ := by sorry
