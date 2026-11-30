-- Prove2me | Theorems.hex_44.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_isCompact_Gamma0Level
-- name    : GroundTheory.Automorphic.GL2Classical.isCompact_Gamma0Level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:51.376694+00:00
-- url     : https://prove2.me/theorems/44f96107-47e0-5faa-8f46-72904538943b
-- title:
--   GL2 Classical: is Compact Gamma0 Level
-- statement:
--   The GL2 Classical construction uses the is Compact Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L397-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L397-L399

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

theorem GroundTheory.Automorphic.GL2Classical.isCompact_Gamma0Level : IsCompact (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) := by sorry
