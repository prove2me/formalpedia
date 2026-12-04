-- Prove2me | solution 1 for CertDRO.Conc.cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:45:33.640474+00:00
-- url     : https://prove2.me/submissions/9dd9734f-364f-4fbe-bbc1-55d1fbbe0ff2

import Definitions.hex_df.hex_8e.Def_CertDRO_Conc_model

open CertDRO.Conc in
theorem solution {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz K : ℝ)
    (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ)) :
    ∀ θ ∈ Θ, ∀ z ∈ Z, 0 ≤ c (T θ z) z ∧ c (T θ z) z ≤ K := by
  intro θ hθ z hz
  obtain ⟨hTz, hmax⟩ := hT θ hθ z hz
  refine ⟨hA.nonneg _ hTz z hz, ?_⟩
  rcases hcase with ⟨hI, rfl⟩ | ⟨hII, rfl⟩
  · have h1 := hI.lip_fst _ hTz z hz z hz
    rw [hA.diag z hz, sub_zero] at h1
    have h2 : ‖T θ z - z‖ ≤ 2 * Mz := by
      linarith [norm_sub_le (T θ z) z, hZbdd _ hTz, hZbdd z hz]
    nlinarith [le_abs_self (c (T θ z) z), hI.nonneg]
  · have hγ0 : 0 < γ := lt_of_le_of_lt hB.nonneg.2.1 hγ
    have h := hmax z hz
    rw [hA.diag z hz] at h
    rw [le_div_iff₀ hγ0]
    linarith [(hII.range θ hθ z hz).1, (hII.range θ hθ _ hTz).2]
