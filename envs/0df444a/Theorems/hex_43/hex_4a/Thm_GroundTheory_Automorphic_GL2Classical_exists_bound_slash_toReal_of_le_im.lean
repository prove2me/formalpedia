-- Prove2me | Theorems.hex_43.hex_4a.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_slash_toReal_of_le_im
-- name    : GroundTheory.Automorphic.GL2Classical.exists_bound_slash_toReal_of_le_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:30.330136+00:00
-- url     : https://prove2.me/theorems/434a08f8-6d8c-5ca9-a585-7f54d0b7fd16
-- title:
--   GL2 Classical: exists bound slash to Real of le im
-- statement:
--   The GL2 Classical construction uses the exists bound slash to Real of le im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L47-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L47-L101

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

theorem GroundTheory.Automorphic.GL2Classical.exists_bound_slash_toReal_of_le_im (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (δ : GL (Fin 2) ℚ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, ∀ z : ℍ, t₀ ≤ z.im → ‖((f : ℍ → ℂ) ∣[k] toReal δ) z‖ ≤ B := by sorry
