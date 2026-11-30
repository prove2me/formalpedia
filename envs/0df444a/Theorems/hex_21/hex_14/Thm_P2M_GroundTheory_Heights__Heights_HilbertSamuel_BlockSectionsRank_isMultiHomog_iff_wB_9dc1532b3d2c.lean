-- Prove2me | Theorems.hex_21.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isMultiHomog_iff_wB_9dc1532b3d2c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isMultiHomog_iff_wB_9dc1532b3d2c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:00.413349+00:00
-- url     : https://prove2.me/theorems/2114e50b-eaab-58e0-954e-ab9da289b35b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Multi Homog iff w B 9dc1532b3d2c: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Multi Homog iff w
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Multi Homog iff w B 9dc1532b3d2c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank is Multi Homog iff w B 9dc1532b3d2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L76-L86

import Mathlib
import Definitions.hex_99.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_dc.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockSectionsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockSectionsRank
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isMultiHomog_iff_wB_9dc1532b3d2c (f : MRing ι) (a : K → ℕ) :
    IsMultiHomog f a ↔ IsWeightedHomogeneous wB f a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«isMultiHomog_iff_wB» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_isMultiHomog_iff_wB_9dc1532b3d2c
