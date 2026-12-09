-- Prove2me | solution 1 for YM193Core.thm2_schur_degree_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:52:06.885451+00:00
-- url     : https://prove2.me/submissions/5ab3c19f-738d-43af-8962-4ece97374878

import Theorems.hex_1e.hex_9a.Thm_YM193Core_add_assoc_c
import Theorems.hex_7a.hex_68.Thm_YM193Core_add_comm_c
import Theorems.hex_c5.hex_0a.Thm_YM193Core_add_swap23

open YM193Core

theorem solution (m3 p q : Nat) :
    let m2 := m3 + 1 + p
    let m1 := m2 + 1 + q
    (m3 + p + q) + (m3 + p) + m3 + 3 = m1 + m2 + m3 :=
  calc ((m3 + p + q) + (m3 + p) + m3) + 3
    _ = ((m3 + p + q) + (m3 + p)) + (m3 + 3) := add_assoc_c _ m3 3
    _ = (((m3 + p + q) + 2) + ((m3 + p) + 1)) + m3 := by
      -- Direct constructive check using commutativity/associativity:
      let A := m3 + p + q
      let B := m3 + p
      have h3 : m3 + 3 = (2 + 1) + m3 := add_comm_c m3 3
      calc (A + B) + (m3 + 3)
        _ = (A + B) + ((2 + 1) + m3) := congrArg ((A + B) + ·) h3
        _ = ((A + B) + (2 + 1)) + m3 := (add_assoc_c (A + B) (2 + 1) m3).symm
        _ = ((A + 2) + (B + 1)) + m3 := congrArg (· + m3) (add_swap23 A B 2 1)
    _ = ((m3 + 1 + p + 1 + q) + (m3 + 1 + p)) + m3 := by
      have hb : (m3 + p) + 1 = (m3 + 1) + p :=
        calc (m3 + p) + 1
          _ = m3 + (p + 1) := add_assoc_c m3 p 1
          _ = m3 + (1 + p) := congrArg (m3 + ·) (add_comm_c p 1)
          _ = (m3 + 1) + p := (add_assoc_c m3 1 p).symm
      have ha : (m3 + p + q) + 2 = (((m3 + 1) + p) + 1) + q :=
        calc (m3 + p + q) + (1 + 1)
          _ = ((m3 + p + q) + 1) + 1 := (add_assoc_c (m3 + p + q) 1 1).symm
          _ = ((m3 + p) + (q + 1)) + 1 := congrArg (· + 1) (add_assoc_c (m3 + p) q 1)
          _ = ((m3 + p) + (1 + q)) + 1 := congrArg (fun x => ((m3 + p) + x) + 1) (add_comm_c q 1)
          _ = (((m3 + p) + 1) + q) + 1 := congrArg (· + 1) (add_assoc_c (m3 + p) 1 q).symm
          _ = ((((m3 + 1) + p)) + q) + 1 := congrArg (fun x => (x + q) + 1) hb
          _ = ((m3 + 1) + p) + (q + 1) := add_assoc_c ((m3 + 1) + p) q 1
          _ = ((m3 + 1) + p) + (1 + q) := congrArg (((m3 + 1) + p) + ·) (add_comm_c q 1)
          _ = (((m3 + 1) + p) + 1) + q := (add_assoc_c ((m3 + 1) + p) 1 q).symm
      exact congrArg (· + m3) (Eq.trans (congrArg (· + ((m3 + p) + 1)) ha) (congrArg ((((m3 + 1) + p) + 1 + q) + ·) hb))
