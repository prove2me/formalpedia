-- Prove2me | solution 1 for gap_semiprime_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:34.703207+00:00
-- url     : https://prove2.me/submissions/4e5a18df-fb99-4b0f-abac-ba71a51a0c65

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    Squarefree n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hc : p.Coprime (p + k) :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
      rcases (Nat.dvd_prime hq).mp hd with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact absurd (by omega) hk
  exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩

/-! # Family A: gap-generalized umbrella (A10–A18) -/
