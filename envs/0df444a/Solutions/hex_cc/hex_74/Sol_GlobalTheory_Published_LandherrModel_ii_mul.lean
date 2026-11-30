-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.ii_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:22.966147+00:00
-- url     : https://prove2.me/submissions/447160db-b0bc-4628-b73f-61523d219b96

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd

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
theorem _root_.solution : ii * ii = -1 := by
  have h := IsCyclotomicExtension.zeta_spec 4 ℚ Qi
  have := (h.pow (a := 2) (b := 2) (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  rw [← this, pow_two]; rfl
end GlobalTheory.Published.LandherrModel
