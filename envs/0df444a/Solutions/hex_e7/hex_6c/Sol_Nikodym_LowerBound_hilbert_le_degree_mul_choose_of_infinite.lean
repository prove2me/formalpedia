-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:01:19.971785+00:00
-- url     : https://prove2.me/submissions/e08b722f-27b8-40a3-85f7-e06590e8ab1e

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Theorems.hex_85.hex_73.Thm_Nikodym_LowerBound_eventually_sum_choose_le_hilbert
import Theorems.hex_5a.hex_d3.Thm_Nikodym_LowerBound_exists_hilbert_bounds
import Theorems.hex_f6.hex_83.Thm_Nikodym_LowerBound_hilbert_le_degree_mul_choose_of_eventually_bounds


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] (t : ℕ) : hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I) := by
  obtain ⟨Δ, e, hΔ, hlow, hup⟩ := exists_hilbert_bounds I
  exact hilbert_le_degree_mul_choose_of_eventually_bounds hΔ
    (eventually_sum_choose_le_hilbert hlow) hup t
end Nikodym.LowerBound
