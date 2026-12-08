-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rak_div_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:46:37.91368+00:00
-- url     : https://prove2.me/submissions/d058e1fe-445e-4758-b3e9-f741b6f5394b

theorem solution (p q g : Nat) :
    p ∣ p * q * g := by
  refine ⟨q * g, ?_⟩
  rw [Nat.mul_assoc]
