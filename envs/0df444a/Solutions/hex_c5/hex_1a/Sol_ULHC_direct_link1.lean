-- Prove2me | solution 1 for ULHC.direct_link1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:17:03.981206+00:00
-- url     : https://prove2.me/submissions/aa46e183-0fc5-477b-b84b-5d59fea27d37

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
import Theorems.hex_c1.hex_31.Thm_ULHC_endCell_mk2
import Theorems.hex_ea.hex_6c.Thm_ULHC_besideA_not_mem
import Theorems.hex_93.hex_ce.Thm_ULHC_besideA_ne
import Theorems.hex_49.hex_be.Thm_ULHC_besideA_not_mid
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {V : Finset Pt} {G : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
    (hk : k % 2 = 0) {σ τ : StripSpec} (hl : CR2 V G σ τ)
    (hσe : endCell σ = cellJ c s (k + 1)) (hd : τ.c = nb (cellJ c s (k + 1)) (latA s))
    (ht : τ.s = s ∨ (τ.s = s.opp ∧ τ.n = 1)) : CR2 V G ⟨c, s, k + 2⟩ τ := by
  obtain ⟨_, _, h1, hp, hc, _, _, _, _, _, hcg, hcu⟩ := hl
  rw [hσe] at hp hcu
  have hcellτ : ∀ j < τ.n, cellJ τ.c τ.s j = cellJ (nb (cellJ c s (k + 1)) (latA s)) s j := by
    intro j hj
    rcases ht with h | ⟨h, h1'⟩
    · rw [hd, h]
    · obtain rfl : j = 0 := by omega
      rw [cellJ_zero, cellJ_zero, hd]
  unfold CR2
  dsimp only
  refine ⟨by omega, by omega, h1, hp, hc, fun j hj i hi x hx => ?_, fun j hj => ?_, fun hev x hx => ?_,
    ?_, ?_, hcg, hcu⟩
  · rw [hcellτ j hj] at hx
    exact besideA_not_mem c s (show i < k + 1 by simp only at hi; omega) hx
  · rw [hcellτ j hj, endCell_mk2]; exact besideA_ne c s _ _ _
  · rcases ht with h | ⟨_, h1'⟩
    · have hn : 2 ≤ τ.n := by omega
      unfold endCell at hx; rw [hcellτ _ (by omega), show k + 1 + 0 = k + 1 from rfl] at hx
      rw [endCell_mk2]
      have : cellJ (nb (cellJ c s (k + 1)) (latA s)) s (τ.n - 1) =
          cellJ (nb (cellJ c s (k + 1 + (τ.n - 1))) (latA s)) s 0 := by
        obtain ⟨p, q⟩ := c; cases s <;> simp [nb, latA, cellJ] <;> omega
      rw [this] at hx
      exact besideA_not_mem c s (show k + 1 < k + 1 + (τ.n - 1) by omega) hx
    · omega
  · rw [show k + 2 - 2 = k from rfl, hd]
    exact (besideA_not_mid c s k (ht.elim Or.inl (fun h => Or.inr h.1))).1
  · rw [show k + 2 - 2 = k from rfl, hd]
    exact (besideA_not_mid c s k (ht.elim Or.inl (fun h => Or.inr h.1))).2
end ULHC
