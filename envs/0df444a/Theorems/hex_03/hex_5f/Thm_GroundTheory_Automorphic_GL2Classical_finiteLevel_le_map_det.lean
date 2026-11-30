-- Prove2me | Theorems.hex_03.hex_5f.Thm_GroundTheory_Automorphic_GL2Classical_finiteLevel_le_map_det
-- name    : GroundTheory.Automorphic.GL2Classical.finiteLevel_le_map_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:55:19.205864+00:00
-- url     : https://prove2.me/theorems/035f4585-c3e7-5049-adbe-7fa8d305ae0c
-- title:
--   GL2 Classical: finite Level le map det
-- statement:
--   The GL2 Classical construction uses the finite Level le map det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ExistsIntOfMemIntegralFiniteAdeles.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ExistsIntOfMemIntegralFiniteAdeles.lean#L162-L165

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

theorem GroundTheory.Automorphic.GL2Classical.finiteLevel_le_map_det :
    finiteLevel 0 ≤ (Gamma0Level N).map
      (Matrix.GeneralLinearGroup.det : FiniteAdelicGL ℚ 2 →* 𝔸fˣ) := by sorry
