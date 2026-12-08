-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.regular_handshake_edges
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:26:30.524891+00:00
-- url     : https://prove2.me/submissions/afb59e47-232f-4542-9584-1d1470b4fcb0

theorem solution (n k m : Nat) (h : 2 * m = n * k) (hk : 2 <= k) :
    n <= m := by
  have h1 : n * 2 <= n * k := Nat.mul_le_mul_left n hk
  have h2 : 2 * n = n * 2 := Nat.mul_comm 2 n
  omega
