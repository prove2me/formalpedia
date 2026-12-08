-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_div_step2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:02:40.08721+00:00
-- url     : https://prove2.me/submissions/37a95ad5-fda4-41da-af7c-30fc398ab357

theorem solution (a m : Nat) : (a - 1) * m ∣ (a - 1) * m * m :=
  ⟨m, rfl⟩
