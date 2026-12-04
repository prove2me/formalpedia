-- Prove2me | Theorems.hex_08.hex_e0.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_commute_levi_boundary_and_lift
-- name    : GlobalTheory.CompanionTheory.PairMult.CapProdProof.commute_levi_boundary_and_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:15.411608+00:00
-- url     : https://prove2.me/theorems/08e063ce-24ac-57a0-b8f4-b49f82dd9407
-- title:
--   Cap Prod Proof: commute levi boundary and lift
-- statement:
--   The Cap Prod Proof construction uses the commute levi boundary and lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L64-L94

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.PairMult.CapProdProof.commute_levi_boundary_and_lift (n M : ℕ) (lev : Fin n → ℕ) (h : ∑ i, sz lev M i = n) (hm : Monotone lev)
    (hlev : ∀ (i : Fin M) (p : Fin (sz lev M i)), lev (GlobalTheory.SmGL.stdBlocks (sz lev M) h ⟨i, p⟩) = (i : ℕ))
    (s : Bool) (Y : ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (hP : PairRel E1 E2) :
    (∀ l, inUL lev l → Commute (Tl E1 E2 l) (ev2 E1 E2 (injL s (fa n Y)))) ∧
      ∀ x : V, ∃ w : Lt n → V, ev2 E1 E2 (injL s (fa n Y)) x - evB lev E1 E2 (injL s (fb (sz lev M) h Y)) x =
        ∑ l : Lt n, if inUL lev l then Tl E1 E2 l (w l) else 0 := by sorry
