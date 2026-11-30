-- Prove2me | Theorems.hex_40.hex_e0.Thm_GroundTheory_Automorphic_GL2Classical_exists_decomposition
-- name    : GroundTheory.Automorphic.GL2Classical.exists_decomposition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:19.923067+00:00
-- url     : https://prove2.me/theorems/40e03c92-5036-5867-ba74-b18894f141e9
-- title:
--   GL2 Classical: exists decomposition
-- statement:
--   The GL2 Classical construction uses the exists decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L168-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L168-L188

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.exists_decomposition (g : AdelicGL ℚ 2) :
    ∃ γ : GL (Fin 2) ℚ, ∃ h : GL (Fin 2) ℝ, 0 < h.det.val ∧ ∃ u ∈ Gamma0Level N,
      g = diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u := by sorry
