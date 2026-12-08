-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.regular_handshake_edges
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:31:42.979224+00:00
-- url     : https://prove2.me/submissions/6881b93d-b0b5-463c-a770-ec9ca3cf4c0b

theorem solution (n k m : Nat) (h : 2 * m = n * k) (hk : 2 <= k) :
    n <= m := by
  have h1 : 2 * n <= n * k := by
    rw [Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_left n hk
  omega
