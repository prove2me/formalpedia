-- Prove2me | Theorems.hex_0a.hex_70.Thm_GlobalTheory_Ggeo_bT_add_div_le_three_halves
-- name    : GlobalTheory.Ggeo.bT_add_div_le_three_halves
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:08.463622+00:00
-- url     : https://prove2.me/theorems/0a70c171-2358-59db-8240-ae9fbe39605f
-- title:
--   Ggeo: b T add div le three halves
-- statement:
--   The Ggeo construction uses the b T add div le three halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopSizeAddLeThreeHalvesScale.lean#L10-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopSizeAddLeThreeHalvesScale.lean#L10-L52

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_11.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopSizeAddLeThreeHalvesScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.Ggeo

theorem GlobalTheory.Ggeo.bT_add_div_le_three_halves : ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L), 4 ≤ L.sc.x →
    ∀ t, (L.bT t : ℝ) + L.sc.b' / L.sc.x ≤ 3 / 2 * L.sc.b' := by sorry
