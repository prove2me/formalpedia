-- Prove2me | solution 1 for GlobalTheory.FilGrowth.weight_le_of_mem_wtSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:55:27.134353+00:00
-- url     : https://prove2.me/submissions/d6c6ea6f-1fdc-4af6-96b9-5b8e854af26e

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Theorems.hex_82.hex_c3.Thm_Formalism_REAL_kWtOrth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FilGrowth
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.FilGrowth
theorem _root_.solution (hU : KUnit ε E) {R : ℝ} {μ : Fin n → ℝ} {y : V}
    (hy : y ∈ wtSpan E R) (hy0 : y ≠ 0) (hμ : IsWeight E μ y) (a : Fin n) : |μ a| ≤ R := by
  by_contra hlt
  have : wtSpan E R ≤ LinearMap.ker (innerₛₗ ℂ y) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨ν, h1, h2⟩
    have hne : μ ≠ ν := by
      rintro rfl
      exact hlt (h2 a)
    exact kWtOrth V n ε E μ ν y z hU hμ h1 hne
  have h0 : ⟪y, y⟫_ℂ = 0 := this hy
  exact hy0 (inner_self_eq_zero.1 h0)
end GlobalTheory.FilGrowth
