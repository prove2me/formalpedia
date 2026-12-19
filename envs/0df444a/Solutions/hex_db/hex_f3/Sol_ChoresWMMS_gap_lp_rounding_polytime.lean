-- Prove2me | solution 1 for ChoresWMMS.gap_lp_rounding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:37.208356+00:00
-- url     : https://prove2.me/submissions/57da6000-8d32-44a8-bc02-81bc35ff0bd9

import Theorems.hex_a9.hex_72.Thm_ChoresWMMS_gap_lp_solve_polytime
import Theorems.hex_28.hex_23.Thm_ChoresWMMS_gap_frac_round_polytime
import Theorems.hex_79.hex_c1.Thm_ChoresWMMS_gap_lp_rational_solution
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

open Finset ChoresWMMS ChoresWMMS.RatInstance

theorem solution :
    ∃ R : List Bool → List Bool, CookPvsNP.PolyTimeComputable R ∧
      ∀ (I : RatInstance) (T : Fin (I.nPred + 1) → ℚ), I.toInstance.Valid →
        (∃ x : Fin (I.nPred + 1) → Fin I.m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
          (∀ i j, 0 < x i j → (I.v i j : ℝ) ≤ T i) ∧
          (∀ i, ∑ j, (I.v i j : ℝ) * x i j ≤ T i)) →
        ∃ A : Fin I.m → Fin (I.nPred + 1),
          R (I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i))) =
            allocationCode A ∧
          ∀ i, I.toInstance.cost i (bundle A i) ≤ 2 * T i := by
  obtain ⟨S, hSpoly, hS⟩ := gap_lp_solve_polytime
  obtain ⟨Rd, hRpoly, hR⟩ := gap_frac_round_polytime
  refine ⟨Rd ∘ S, CookPvsNP.polyTimeComputable_comp S Rd hSpoly hRpoly, ?_⟩
  intro I T hI hfeas
  have hq := gap_lp_rational_solution I.v T hfeas
  obtain ⟨x, hx0, hx1, hxs, hxl, hSx⟩ := hS I T hq
  obtain ⟨A, hA, hAc⟩ := hR I T x hI hx0 hx1 hxs hxl
  exact ⟨A, by rw [Function.comp_apply, hSx, hA], hAc⟩
