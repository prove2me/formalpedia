-- Prove2me | solution 1 for DaviesMFHeis.proposition_F_14
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:52:16.724184+00:00
-- url     : https://prove2.me/submissions/815ee428-177f-4521-822a-673b90b1dcfd

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_76.hex_dc.Thm_DaviesMFHeis_rank_one_zero_weight_presentation
import Theorems.hex_90.hex_fd.Thm_DaviesMFHeis_spin_resolved_magnetization_lower


open DaviesMFHeis MFHeisGibbs

theorem solution :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → β < 2 → ∀ n : ℕ, 1 ≤ n → ∀ O ∈ Asec2 n 1 0,
      c * (2 - β) * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := by
  refine ⟨Real.exp (-2) / 2985984, div_pos (Real.exp_pos _) (by norm_num), ?_⟩
  intro β hb hot n hn X hX
  obtain ⟨o,rfl⟩ := rank_one_zero_weight_presentation n hn X hX
  exact spin_resolved_magnetization_lower β hb hot n hn o
