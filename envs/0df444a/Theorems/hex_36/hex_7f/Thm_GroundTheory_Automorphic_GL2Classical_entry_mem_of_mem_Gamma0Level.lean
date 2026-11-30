-- Prove2me | Theorems.hex_36.hex_7f.Thm_GroundTheory_Automorphic_GL2Classical_entry_mem_of_mem_Gamma0Level
-- name    : GroundTheory.Automorphic.GL2Classical.entry_mem_of_mem_Gamma0Level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:41.775404+00:00
-- url     : https://prove2.me/theorems/367ff828-3fbb-5962-9c14-ad1b3edfbcee
-- title:
--   GL2 Classical: entry mem of mem Gamma0 Level
-- statement:
--   The GL2 Classical construction uses the entry mem of mem Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L127-L129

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

theorem GroundTheory.Automorphic.GL2Classical.entry_mem_of_mem_Gamma0Level {k : FiniteAdelicGL ℚ 2} (hk : k ∈ Gamma0Level N) (a b : Fin 2) :
    (k : Matrix (Fin 2) (Fin 2) 𝔸f) a b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by sorry
