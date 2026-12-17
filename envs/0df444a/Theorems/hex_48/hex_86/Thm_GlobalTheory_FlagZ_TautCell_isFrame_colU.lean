-- Prove2me | Theorems.hex_48.hex_86.Thm_GlobalTheory_FlagZ_TautCell_isFrame_colU
-- name    : GlobalTheory.FlagZ.TautCell.isFrame_colU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:08.764527+00:00
-- url     : https://prove2.me/theorems/4886d778-8819-530f-930f-d83f9d390506
-- title:
--   Taut Cell: is Frame col U
-- statement:
--   The Taut Cell construction uses the is Frame col U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalFlagCellFrame.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalFlagCellFrame.lean#L34-L35

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_76.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFlAlt
import Definitions.hex_33.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStalkColumnSpan
import Definitions.hex_fb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagStalkSpan
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrame
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalk
import Definitions.hex_72.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagCellFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ
set_option autoImplicit false
noncomputable section
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautCell
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagZ.TautCell.isFrame_colU (w : ι → Equiv.Perm (Fin N)) (τ : ι) : VB.IsFrame (colU w τ) := by sorry
