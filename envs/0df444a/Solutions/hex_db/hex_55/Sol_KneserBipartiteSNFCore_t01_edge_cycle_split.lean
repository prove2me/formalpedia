-- Prove2me | solution 1 for KneserBipartiteSNFCore.t01_edge_cycle_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:06:11.629614+00:00
-- url     : https://prove2.me/submissions/c43cb9a1-44db-44cf-b7d4-dcc7d82c7833

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution (n : Nat) (hn : n >= 6) :
    edgeCount n = n + k2Nullity n := by
  unfold edgeCount k2Nullity
  have h1 : 2 * n ≤ n * 5 := by omega
  have h2 : n * 5 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have h3 : 2 * n ≤ n * (n - 1) := Nat.le_trans h1 h2
  have h : n ≤ n * (n - 1) / 2 := by
    have : 2 * n / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h3
    omega
  unfold edgeCount
  omega
