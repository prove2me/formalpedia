-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound.abs_wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:14:41.036499+00:00
-- url     : https://prove2.me/submissions/cdb052c6-df06-409c-b2c1-e4f59b98f0c2

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_24.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBound
import Theorems.hex_81.hex_5d.Thm_GlobalTheory_CompanionTheory_RgCOBlock_ClusterBound_card_first_le
import Theorems.hex_e8.hex_f9.Thm_GlobalTheory_CompanionTheory_RgCOBlock_ClusterBound_card_second_le
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound
namespace GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound
theorem _root_.solution {n : ℕ} (A : Finset (Pos n)) (c : Fin n) : |wt A c| ≤ n := by
  have h1 : (((A.filter fun i => i.1.1 = c).card : ℕ) : ℝ) ≤ n := by
    exact_mod_cast card_first_le A c
  have h2 : (((A.filter fun i => i.1.2 = c).card : ℕ) : ℝ) ≤ n := by
    exact_mod_cast card_second_le A c
  have h3 : (0 : ℝ) ≤ ((A.filter fun i => i.1.1 = c).card : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ ((A.filter fun i => i.1.2 = c).card : ℕ) := Nat.cast_nonneg _
  unfold wt
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound
