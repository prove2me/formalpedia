-- Prove2me | Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
-- name    : GroundTheory.Automorphic.GodementJacquet.qs_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:57:52.788158+00:00
-- url     : https://prove2.me/theorems/1178ae50-30cb-539f-a218-01948bf0b969
-- title:
--   Godement Jacquet: qs ne zero
-- statement:
--   The Godement Jacquet construction uses the qs ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaDefs.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaDefs.lean#L196-L198

import Mathlib
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal ValuativeRel Topology Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.qs_ne_zero (s : ℂ) : qs F s ≠ 0 := by sorry
