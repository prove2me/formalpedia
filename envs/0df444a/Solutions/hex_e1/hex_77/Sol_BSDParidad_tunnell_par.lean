-- Prove2me | solution 1 for BSDParidad.tunnell_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:15.602492+00:00
-- url     : https://prove2.me/submissions/798b112b-f82a-4806-8510-9310aba0b144

import Mathlib.Tactic
import Definitions.hex_60.hex_50.Def_BSDParidad
import Theorems.hex_7d.hex_8a.Thm_BSDParidad_even_card_of_fixedPointFree_involution

set_option autoImplicit true
open BSDParidad
namespace BSDParidad
theorem _root_.solution (a c n : ℤ) (ha : Even a) (hc : Even c) (hn : Odd n) (_hn0 : 0 ≤ n)
    (_ha_pos : 0 < a) (_hc_pos : 0 < c) :
    Even (solTunnell a c n).card := by
  apply even_card_of_fixedPointFree_involution (solTunnell a c n) (fun p => (p.1, -p.2.1, p.2.2))
  · intro p hp
    simp only [solTunnell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, heq⟩ := hp
    exact ⟨⟨⟨hx1, hx2⟩, ⟨by omega, by omega⟩, ⟨hz1, hz2⟩⟩, by rw [neg_sq]; exact heq⟩
  · intro p hp
    simp
  · intro p hp hcon
    simp only [solTunnell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨_, heq⟩ := hp
    have hy0 : p.2.1 = 0 := by
      have heqp : (p.1, -p.2.1, p.2.2) = p := hcon
      have : -p.2.1 = p.2.1 := congrArg (fun q => q.2.1) heqp
      omega
    rw [hy0] at heq
    have heven : Even (a * p.1 ^ 2 + (0 : ℤ) ^ 2 + c * p.2.2 ^ 2) := by
      obtain ⟨k, hk⟩ := ha
      obtain ⟨j, hj⟩ := hc
      exact ⟨k * p.1 ^ 2 + 0 + j * p.2.2 ^ 2, by rw [hk, hj]; ring⟩
    rw [heq] at heven
    exact (Int.not_odd_iff_even.mpr heven) hn
end BSDParidad
