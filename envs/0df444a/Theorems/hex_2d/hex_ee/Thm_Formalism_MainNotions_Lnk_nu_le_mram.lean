-- Prove2me | Theorems.hex_2d.hex_ee.Thm_Formalism_MainNotions_Lnk_nu_le_mram
-- name    : Formalism.MainNotions.Lnk.nu_le_mram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:08:35.946052+00:00
-- url     : https://prove2.me/theorems/2deefd50-35e6-53a5-b78d-60b2d40d3361
-- title:
--   Lnk: nu le mram
-- statement:
--   The Lnk construction uses the nu le mram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkPk.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkPk.lean#L121-L130

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_a6.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SlopesMFOfCountFam
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.Lnk.nu_le_mram {D : D7} {L : SizeData₂ D} (hNu : DV.NuDef D L) (hT : NuAtT D L) (u : D.what₂.Word) :
    L.NuLat u ≤ DV.MramL D u := by sorry
