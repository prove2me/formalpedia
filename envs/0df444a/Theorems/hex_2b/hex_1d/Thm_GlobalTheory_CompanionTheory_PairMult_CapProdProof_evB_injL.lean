-- Prove2me | Theorems.hex_2b.hex_1d.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_evB_injL
-- name    : GlobalTheory.CompanionTheory.PairMult.CapProdProof.evB_injL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:16.753741+00:00
-- url     : https://prove2.me/theorems/2b1d20af-7ec7-5208-a893-c369951605a9
-- title:
--   Cap Prod Proof: ev B inj L
-- statement:
--   The Cap Prod Proof construction uses the ev B inj L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L26-L33

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CapProdProof
open Formalism.REAL (GlRel qdet)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PairMult.CapProdProof.evB_injL (lev : Fin n → ℕ) (X1 X2 : Fin n → Fin n → Module.End ℂ W) (s : Bool)
    (z : FreeAlgebra ℂ (Fin n × Fin n)) :
    evB lev X1 X2 (injL s z) = CompanionTheory.RgExh.U.evL lev (if s then X1 else X2) z := by sorry
