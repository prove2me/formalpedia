-- Prove2me | Theorems.hex_17.hex_30.Thm_GroundTheory_Automorphic_GL2Classical_mem_Gamma0Level
-- name    : GroundTheory.Automorphic.GL2Classical.mem_Gamma0Level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:11.774135+00:00
-- url     : https://prove2.me/theorems/1730172b-a6a8-5692-8393-90c1ac44481d
-- title:
--   GL2 Classical: mem Gamma0 Level
-- statement:
--   The GL2 Classical construction uses the mem Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ExistsIntOfMemIntegralFiniteAdeles.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ExistsIntOfMemIntegralFiniteAdeles.lean#L114-L117

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.mem_Gamma0Level {g : FiniteAdelicGL ℚ 2} :
    g ∈ Gamma0Level N ↔
      g ∈ integralFiniteGL ℚ 2 ∧ (g : Matrix (Fin 2) (Fin 2) 𝔸f) 1 0 ∈ levelIdeal N := by sorry
