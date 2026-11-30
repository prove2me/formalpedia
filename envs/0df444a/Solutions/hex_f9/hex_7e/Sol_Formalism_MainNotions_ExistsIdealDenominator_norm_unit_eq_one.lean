-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.norm_unit_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:17.205002+00:00
-- url     : https://prove2.me/submissions/c8f9ef48-ba9a-4d6d-81e7-adb9e61a2024

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {K O : Type} [NormedField K] [CommRing O] [Algebra O K]
    (hball : ∀ x : K, ‖x‖ ≤ 1 ↔ x ∈ (algebraMap O K).range) (u : Oˣ) : ‖algebraMap O K (u : O)‖ = 1 := by
  apply le_antisymm ((hball _).2 ⟨_, rfl⟩)
  have h1 : ‖algebraMap O K ((u⁻¹ : Oˣ) : O)‖ ≤ 1 := (hball _).2 ⟨_, rfl⟩
  have h2 : algebraMap O K (u : O) * algebraMap O K ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h3 : ‖algebraMap O K (u : O)‖ * ‖algebraMap O K ((u⁻¹ : Oˣ) : O)‖ = 1 := by
    rw [← norm_mul, h2, norm_one]
  nlinarith [norm_nonneg (algebraMap O K (u : O)), norm_nonneg (algebraMap O K ((u⁻¹ : Oˣ) : O))]
end Formalism.MainNotions.ExistsIdealDenominator
