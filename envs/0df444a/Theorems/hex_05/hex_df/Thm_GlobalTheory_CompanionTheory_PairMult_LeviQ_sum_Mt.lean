-- Prove2me | Theorems.hex_05.hex_df.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_sum_Mt
-- name    : GlobalTheory.CompanionTheory.PairMult.LeviQ.sum_Mt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:51:13.609915+00:00
-- url     : https://prove2.me/theorems/05df66ae-615c-580d-9cb9-27a2a412ac70
-- title:
--   Levi Q: sum Mt
-- statement:
--   The Levi Q construction uses the sum Mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L170-L176

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_anti
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm
import Theorems.hex_6b.hex_f6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_mul
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
import Theorems.hex_89.hex_8f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_sum_right
import Theorems.hex_42.hex_d0.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_bracket_wedge_formula
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_a
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_c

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open GlobalTheory.CompanionTheory.RealMult.TorC (br Dm br_mul br_add_left br_add_right br_smul_right br_sum_right br_anti dm_a dm_c bracket_wedge_formula
  br_lift_dm)

theorem GlobalTheory.CompanionTheory.PairMult.LeviQ.sum_Mt {M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Bool) (p q : Fin n) (l : Lt n) (f : Lt n → M) :
    ∑ m, Mt s p q l m • f m = ∑ k : Pos n, adC p q l.2 k • f ((s == l.1), k) := by sorry
