-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.no_three_consec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:00:11.425713+00:00
-- url     : https://prove2.me/submissions/2e80b11f-f610-465f-a776-bc4db26e4343

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
import Theorems.hex_8f.hex_39.Thm_Scott1980_Neighborhood_Exercise516_odd_of_consec_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (j : ℕ) : ¬ (tm j = tm (j + 1) ∧ tm (j + 1) = tm (j + 2)) := by
  rintro ⟨h1, h2⟩
  have hj : Odd j := odd_of_consec_eq h1
  have hj1 : Odd (j + 1) := odd_of_consec_eq h2
  rcases hj with ⟨a, rfl⟩
  rcases hj1 with ⟨b, hb⟩
  omega
end Scott1980.Neighborhood.Exercise516
