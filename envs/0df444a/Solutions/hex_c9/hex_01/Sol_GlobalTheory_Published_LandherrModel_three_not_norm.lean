-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.three_not_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:50.813414+00:00
-- url     : https://prove2.me/submissions/5e9da964-a9a1-4c99-8775-07a9ff4d0f0c

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
import Theorems.hex_cc.hex_74.Thm_GlobalTheory_Published_LandherrModel_ii_mul
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_Published_LandherrModel_cc_ii
import Theorems.hex_47.hex_8d.Thm_GlobalTheory_Published_LandherrModel_three_ne_sq_add_sq
import Theorems.hex_67.hex_e3.Thm_GlobalTheory_Published_LandherrModel_exists_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel
namespace GlobalTheory.Published.LandherrModel
theorem _root_.solution : ¬ ∃ x : Qi, (3 : Qi) = x * cc x := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ := exists_coord x
  apply three_ne_sq_add_sq a b
  simp only [cc, map_add, map_mul, map_ratCast, cc_ii] at hx
  have : ((3 : ℚ) : Qi) = ((a ^ 2 + b ^ 2 : ℚ) : Qi) := by
    push_cast
    linear_combination hx - (b : Qi) ^ 2 * ii_mul
  exact_mod_cast this
end GlobalTheory.Published.LandherrModel
