-- Prove2me | Theorems.hex_3d.hex_30.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_tw_self
-- name    : GlobalTheory.CompanionTheory.PairMult.LeviQ.tw_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:35.262469+00:00
-- url     : https://prove2.me/theorems/3d307e6b-f597-5854-b913-af86aec0d553
-- title:
--   Levi Q: tw self
-- statement:
--   The Levi Q construction uses the tw self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L38-L38

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_2b.hex_2e.Thm_CompanionTheory_D_LK_Car_tw_self
import Theorems.hex_44.hex_5a.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_tw_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.LeviQ.tw_self (i : Lt n) : tw i i = 1 := by sorry
