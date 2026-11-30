-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_weierstrass_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:47.796793+00:00
-- url     : https://prove2.me/submissions/a872c4b9-973e-42a1-86fe-3062a30567cd

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Theorems.hex_2c.hex_7d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_constantCoeff_mem
import Theorems.hex_ee.hex_c7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_decomp_unique
import Theorems.hex_bb.hex_98.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_exists_decomp
import Theorems.hex_5a.hex_aa.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_injective
import Theorems.hex_a6.hex_2d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_exists_algHom_X_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (g : O⟦X⟧) (hg : IsDist g) (hD : 1 ≤ wdeg g) :
    ∃ h : O⟦X⟧ →ₐ[O] O⟦X⟧, h X = g ∧ Function.Injective h ∧
      ∀ f : O⟦X⟧, ∃! c : Fin (wdeg g) → O⟦X⟧, f = ∑ i : Fin (wdeg g), X ^ (i : ℕ) * h (c i) := by
  have hg0 : constantCoeff g ∈ IsLocalRing.maximalIdeal O := WeierD.constantCoeff_mem (g := g) hD
  obtain ⟨h, hX⟩ := WeierS.exists_algHom_X_eq hg0
  refine ⟨h, hX, WeierD.injective (g := g) hg hD h hX, fun f => ?_⟩
  obtain ⟨c, hc⟩ := WeierD.exists_decomp (g := g) hg hD h hX f
  exact ⟨c, hc, fun c' hc' => WeierD.decomp_unique (g := g) hg h hX c' c (hc'.symm.trans hc)⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries
