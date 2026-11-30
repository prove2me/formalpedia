-- Prove2me | Theorems.hex_28.hex_9e.Thm_GroundTheory_Automorphic_GL2Classical_mul_mem_heckeSet_right
-- name    : GroundTheory.Automorphic.GL2Classical.mul_mem_heckeSet_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:40.838381+00:00
-- url     : https://prove2.me/theorems/289e2458-c100-5947-a73d-b6014e511754
-- title:
--   GL2 Classical: mul mem hecke Set right
-- statement:
--   The GL2 Classical construction uses the mul mem hecke Set right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L426-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L426-L432

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]
omit [Fact p.Prime]

theorem GroundTheory.Automorphic.GL2Classical.mul_mem_heckeSet_right {k g : FiniteAdelicGL ℚ 2} (hk : k ∈ Gamma0Level N) :
    g * k ∈ heckeSet N p ↔ g ∈ heckeSet N p := by sorry
