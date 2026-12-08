-- Prove2me | solution 1 for RGraphMycielskianSNFCore.mycielskian_clique_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:49:58.59064+00:00
-- url     : https://prove2.me/submissions/5653afb1-f9ed-4456-bdbc-51f7c4ca5cef

theorem solution (n r : Nat) (hn : 2 <= n) (hr : 2 <= r) :
    (r * n - r + 2) + (r - 2) + 1 = r * n + 1 := by
  have hle : r <= r * n := by
    calc
      r = r * 1 := (Nat.mul_one r).symm
      _ <= r * n := Nat.mul_le_mul_left r (by omega)
  omega
