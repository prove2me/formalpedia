-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.norm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:13:55.272773+00:00
-- url     : https://prove2.me/submissions/ccaabc19-d499-4151-893c-3e26cd48f8b8

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_99.hex_ed.Thm_Formalism_MainNotions_ExistsIdealDenominator_norm_iO_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.ExistsIdealDenominator
theorem _root_.solution (i : D.ntw.Tw) (u : (D.ntw.O i)ˣ) : ‖iO i (u : D.ntw.O i)‖ = 1 := by
  have h1 : ‖iO i (u : D.ntw.O i)‖ ≤ 1 := norm_iO_le i _
  have h2 : ‖iO i ((u⁻¹ : (D.ntw.O i)ˣ) : D.ntw.O i)‖ ≤ 1 := norm_iO_le i _
  have h4 : ‖iO i (u : D.ntw.O i)‖ * ‖iO i ((u⁻¹ : (D.ntw.O i)ˣ) : D.ntw.O i)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = _ := h4.symm
    _ ≤ ‖iO i (u : D.ntw.O i)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_one _
end Formalism.MainNotions.ExistsIdealDenominator
