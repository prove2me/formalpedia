-- Prove2me | Theorems.hex_40.hex_82.Thm_CuiWangWei2026_lb_singleton_need
-- name    : CuiWangWei2026.lb_singleton_need
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:33.235353+00:00
-- url     : https://prove2.me/theorems/4082cd70-888f-53f9-8a43-13fd7ffa3900
-- title:
--   Lower bound: singleton owners need their good to be worth enough
-- statement:
--   In an EFX allocation of the lower-bound instance, an agent holding the singleton {h} values h at least as much as any good g that lies in a bundle of at least two goods.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Proof of Theorem 5.1

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem lb_singleton_need (n m : ℕ) (high : Fin n → Fin m → Bool)
    (X : Fin n → Finset (Fin m)) (hE : IsEFX (lbVal n m high) X)
    (i j : Fin n) (h g : Fin m) (hi : X i = {h}) (hg : g ∈ X j) (hj : 2 ≤ (X j).card) :
    lbVal n m high i {g} ≤ lbVal n m high i {h} := by
  sorry

end CuiWangWei2026
