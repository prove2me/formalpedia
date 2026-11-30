-- Prove2me | solution 1 for WilliamsonShmoys.three_vertex_outgoing_dart_fiber_card__p2m_551112cf_8b4c_4517_8603_726684976d71_a2
-- status  : ACCEPTED   (prove)
-- author  : @Nihal
-- created : 2026-10-30T22:49:56.002999+00:00
-- url     : https://prove2.me/submissions/785ca16a-7010-4730-9d83-4011b468abd6

import Theorems.hex_89.hex_d9.Thm_WilliamsonShmoys_three_vertex_outgoing_dart_fiber_card__p2m_551112cf_8b4c_4517_8603_726684976d71_a4

import Mathlib

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : Fintype.card V = 3)
    (hcomplete : ∀ u v : V, u ≠ v → H.Adj u v)
    [DecidableRel H.Adj]
    (v : V) :
    Fintype.card {d : H.Dart // d.fst = v} = 2 :=
  WilliamsonShmoys.three_vertex_outgoing_dart_fiber_card__p2m_551112cf_8b4c_4517_8603_726684976d71_a4 H hV hcomplete v
