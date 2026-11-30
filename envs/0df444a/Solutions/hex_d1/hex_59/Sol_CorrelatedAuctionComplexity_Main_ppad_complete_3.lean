-- Prove2me | solution 3 for CorrelatedAuctionComplexity.Main.ppad_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:54.709604+00:00
-- url     : https://prove2.me/submissions/6119e5b9-cefa-4892-9a94-79f2522eeef4

import Theorems.hex_1e.hex_60.Thm_CorrelatedAuctionComplexity_Main_bounded_input_gcircuit_hard
import Theorems.hex_77.hex_58.Thm_CorrelatedAuctionComplexity_Main_dfpa_fixed_accuracy_membership
import Theorems.hex_a3.hex_80.Thm_CorrelatedAuctionComplexity_Main_gcircuit_to_dfpa
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

set_option autoImplicit false

open CorrelatedAuctionComplexity.Main

theorem restricted_to_general_aux (Q : TetrisHard.Rows.SearchProblem) (ε : ℚ)
    (h : CardinalMatching.SearchReduces Q (dAuctionSearch ε true)) :
    CardinalMatching.SearchReduces Q (dAuctionSearch ε) := by
  obtain ⟨f, g, hf, hg, hc⟩ := h
  refine ⟨f, g, hf, hg, fun s hs => ?_⟩
  obtain ⟨hv, ha⟩ := hc s hs
  obtain ⟨hε, n, A, hdec, hwf, hres⟩ := hv
  refine ⟨⟨hε, n, A, hdec, hwf, fun h => absurd h (by decide)⟩, fun t ht => ha t ?_⟩
  obtain ⟨hlen, n', A', p, hdec', hwf', _, hp, hne⟩ := ht
  refine ⟨hlen, n', A', p, hdec', hwf', fun _ => ?_, hp, hne⟩
  rw [hdec] at hdec'
  cases hdec'
  exact hres rfl

theorem solution :
    ∃ ε : ℚ, 0 < ε ∧ PPADComplete (dAuctionSearch ε) ∧ PPADHard (dAuctionSearch ε true) := by
  obtain ⟨ε₀, hε₀, hhard⟩ := bounded_input_gcircuit_hard
  have hε : 0 < ε₀ / 4000000 := by positivity
  have hred := gcircuit_to_dfpa (ε₀ / 4000000) hε
  have heq : (4000000 : ℚ) * (ε₀ / 4000000) = ε₀ := by ring
  rw [heq] at hred
  have hres : PPADHard (dAuctionSearch (ε₀ / 4000000) true) := fun Q hQ =>
    ConstrSOSP.searchReduces_trans _ _ _ (hhard Q hQ) hred
  exact ⟨ε₀ / 4000000, hε, ⟨dfpa_fixed_accuracy_membership _ hε,
    fun Q hQ => restricted_to_general_aux Q _ (hres Q hQ)⟩, hres⟩
