-- Prove2me | solution 1 for MitoUscDressedThermoCert.exact_resonant_virtual_occupation_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:36:09.458474+00:00
-- url     : https://prove2.me/submissions/b33399a0-4fae-4f70-bbe2-492f39e91823

theorem solution (S w0 Q : Int)
    (hQ : Q + 2 * (w0 * w0) = S * S) :
    2 * (w0 * w0) + Q - 2 * (w0 * S) = S * (S - 2 * w0) /\
    (4 * 64 = 256 /\ 87 * 71 = 6177 /\ 4 * 6177 = 24708) := by
  have h1 : S * (S - 2 * w0) = S * S - 2 * (w0 * S) := by
    rw [Int.mul_sub]
    have hc : S * (2 * w0) = 2 * (w0 * S) := by
      rw [← Int.mul_assoc S 2 w0, Int.mul_comm S 2, Int.mul_assoc 2 S w0, Int.mul_comm S w0]
    rw [hc]
  exact ⟨by omega, ⟨rfl, rfl, rfl⟩⟩
