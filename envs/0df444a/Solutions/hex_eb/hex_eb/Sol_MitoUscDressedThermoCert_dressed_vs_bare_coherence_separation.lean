-- Prove2me | solution 1 for MitoUscDressedThermoCert.dressed_vs_bare_coherence_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:37:45.913313+00:00
-- url     : https://prove2.me/submissions/38dec731-5123-4ae8-8578-acccb6156ce1

theorem solution (kBT k0 w0 n_virt : Int)
    (_hkBT : 0 < kBT) (_hk0 : 0 < k0) (hw0 : 0 < w0) (hn : 0 < n_virt) :
    kBT * (k0 * 0) = 0 /\
    0 < w0 * (2 * n_virt) := by
  have h1 : kBT * (k0 * 0) = 0 := by rw [Int.mul_zero, Int.mul_zero]
  have h2 : 0 < w0 * (2 * n_virt) := Int.mul_pos hw0 (by omega)
  exact ⟨h1, h2⟩
