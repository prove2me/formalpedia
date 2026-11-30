-- Prove2me | Theorems.hex_1f.hex_ad.Thm_GroundTheory_Automorphic_GL2Classical_isCompact_heckeSet
-- name    : GroundTheory.Automorphic.GL2Classical.isCompact_heckeSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:45.701208+00:00
-- url     : https://prove2.me/theorems/1fadf80e-076a-5be7-9c19-6f28cae85dfb
-- title:
--   GL2 Classical: is Compact hecke Set
-- statement:
--   The GL2 Classical construction uses the is Compact hecke Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L408-L410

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

theorem GroundTheory.Automorphic.GL2Classical.isCompact_heckeSet : IsCompact (heckeSet N p) := by sorry
