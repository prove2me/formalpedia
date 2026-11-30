-- Prove2me | Theorems.hex_1b.hex_d3.Thm_GlobalTheory_CountSteps_exp_le_iff
-- name    : GlobalTheory.CountSteps.exp_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:36:11.031976+00:00
-- url     : https://prove2.me/theorems/1bd3d62e-f2f8-56ad-a7a6-fca9d43dd2a2
-- title:
--   Count Steps: exp le iff
-- statement:
--   The Count Steps construction uses the exp le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalLatticeFiltrationSizeProperties.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalLatticeFiltrationSizeProperties.lean#L96-L98

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory GlobalTheory.CountSteps

theorem GlobalTheory.CountSteps.exp_le_iff {c m t : ℝ} (ht : 0 < t) : Real.exp (c - m) ≤ t ↔ c - Real.log t ≤ m := by sorry
