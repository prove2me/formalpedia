-- Prove2me | Theorems.hex_1e.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_AA_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign.AA_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:42:56.706263+00:00
-- url     : https://prove2.me/theorems/1e1c9001-3f24-5c33-84bb-5f46134262bf
-- title:
--   Twist Cover Design: AA ne zero
-- statement:
--   The Twist Cover Design construction uses the AA ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TwistCoverDesign.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TwistCoverDesign.lean#L63-L74

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ca.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistCoverDesign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR.Links
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level)
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign.AA_ne_zero (D : D7) : D.host.AA ≠ 0 := by sorry
