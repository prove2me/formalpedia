-- Prove2me | solution 1 for GlobalTheory.T.norm_equation_mod_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:07.083906+00:00
-- url     : https://prove2.me/submissions/ae9e51d4-2d31-41e7-9f05-38878fb94f35

import Mathlib
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Theorems.hex_f7.hex_91.Thm_GlobalTheory_NormSurjMod_exists_mul_bar_sub_eq_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N → ∀ u : 𝓞 E, (∃ b : 𝓞 E, H.bar u - u = N • b) → (∃ v b : 𝓞 E, u * v - 1 = N • b) → ∃ x b : 𝓞 E, x * H.bar x - u = N • b := by
  first | exact @GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul | exact GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul | (intros; apply GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul <;> assumption)
end _root_.GlobalTheory.T
