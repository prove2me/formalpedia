-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal.IsBlockRoots.le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:42.452863+00:00
-- url     : https://prove2.me/submissions/4ee9b903-88af-4bbd-90e4-2e452f931743

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
namespace IsBlockRoots
theorem _root_.solution {F : Type} [Monoid F] {g : ℕ} {B : Multiset (ℕ × ℕ)} {Rt : Multiset F}
    (h : IsBlockRoots g B Rt) (hR : Rt.Nodup) : ∀ p ∈ B, 0 < p.1 → p.2 ≤ 1 := by
  classical
  obtain ⟨M, rfl, hM, rfl⟩ := h
  intro p hp h0
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  have hc := (hM q hq).1
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (hc ▸ h0)
  have hle : q.1.2 • q.2 ≤ (M.map fun p => p.1.2 • p.2).sum :=
    Multiset.single_le_sum (fun _ _ => Multiset.zero_le _) _ (Multiset.mem_map_of_mem _ hq)
  have h1 := Multiset.count_le_of_le x hle
  have h2 := Multiset.nodup_iff_count_le_one.1 hR x
  rw [Multiset.count_nsmul] at h1
  have h3 := Multiset.one_le_count_iff_mem.2 hx
  nlinarith
end IsBlockRoots
end GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
