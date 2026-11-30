-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.le_mul_covol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:03.326304+00:00
-- url     : https://prove2.me/submissions/c53bfa56-0047-4454-b7bd-888752136f98

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution {G : Type} [Monoid G] [MeasurableSpace G] (Γ : Set G) (μ : Measure G) (h1 : 1 ∈ Γ)
    (h0 : covol Γ μ Set.univ ≠ 0) (L X : ENNReal)
    (h : ∀ D, MeasurableSet D → (∀ x ∈ Set.univ, ∃ γ ∈ Γ, γ * x ∈ D) → L ≤ X * μ D) :
    L ≤ X * covol Γ μ Set.univ := by
  by_cases hX0 : X = 0
  · have hL := h Set.univ MeasurableSet.univ (fun x _ => ⟨1, h1, Set.mem_univ _⟩)
    rw [hX0, zero_mul] at hL ⊢
    exact hL
  by_cases hXt : X = ⊤
  · rw [hXt, ENNReal.top_mul h0]
    exact le_top
  unfold covol
  rw [ENNReal.mul_iInf_of_ne hX0 hXt]
  refine le_iInf fun D => ?_
  rw [ENNReal.mul_iInf_of_ne hX0 hXt]
  refine le_iInf fun hD => ?_
  rw [ENNReal.mul_iInf_of_ne hX0 hXt]
  exact le_iInf fun hcov => h D hD hcov
end GlobalTheory.FlagBase.LeviInt
