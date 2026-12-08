-- Prove2me | solution 1 for NondetConn.ndcc_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:43:47.292703+00:00
-- url     : https://prove2.me/submissions/3e64fbcb-e05c-42f4-93d3-b88263a90997

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn
import Definitions.hex_5b.hex_3a.Def_NondetConn_ndcc

set_option linter.unusedVariables false

namespace NCup
open NondetConn

theorem main (n : ℕ) : ndcc (bConn n) ≤ Nat.clog 2 n.factorial := by
  unfold ndcc
  apply Nat.clog_mono_right
  have hc : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  let e : Fin n.factorial ≃ Equiv.Perm (Fin n) := (Fintype.equivFinOfCardEq hc).symm
  unfold coverNumber
  apply Nat.sInf_le
  refine ⟨fun l => ({e l}, {b | bConn n (e l) b}), ?_, ?_⟩
  · intro l a ha b hb
    simp only [Set.mem_singleton_iff] at ha
    subst ha; exact hb
  · intro a b h
    refine ⟨e.symm a, ?_, ?_⟩
    · simp
    · simpa using h

end NCup

open NondetConn in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ndcc (bConn n) ≤ Nat.clog 2 n.factorial := NCup.main n

