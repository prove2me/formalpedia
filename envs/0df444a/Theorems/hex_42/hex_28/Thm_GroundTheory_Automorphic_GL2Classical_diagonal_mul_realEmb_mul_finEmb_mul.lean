-- Prove2me | Theorems.hex_42.hex_28.Thm_GroundTheory_Automorphic_GL2Classical_diagonal_mul_realEmb_mul_finEmb_mul
-- name    : GroundTheory.Automorphic.GL2Classical.diagonal_mul_realEmb_mul_finEmb_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:26.993465+00:00
-- url     : https://prove2.me/theorems/4228dc02-111e-56f7-a95b-b0dd98e031e7
-- title:
--   GL2 Classical: diagonal mul real Emb mul fin Emb mul
-- statement:
--   The GL2 Classical construction uses the diagonal mul real Emb mul fin Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L181-L188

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

theorem GroundTheory.Automorphic.GL2Classical.diagonal_mul_realEmb_mul_finEmb_mul (δ : GL (Fin 2) ℚ) (a c : GL (Fin 2) ℝ)
    (b d : FiniteAdelicGL ℚ 2) :
    diagonal ℚ 2 δ * realEmb a * finEmb ℚ 2 b * (realEmb c * finEmb ℚ 2 d) =
      diagonal ℚ 2 δ * (realEmb (a * c) * finEmb ℚ 2 (b * d)) := by sorry
