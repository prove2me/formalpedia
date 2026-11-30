-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma_CData_norm___le_72dfc6dbdf86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:45.896037+00:00
-- url     : https://prove2.me/submissions/6f4c7635-e145-41e2-bb2a-c017b4d66325

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_24.hex_7c.Thm_Formalism_MainNotions_BridgeLemma_coefficient_le_decay_bound
import Theorems.hex_a6.hex_74.Thm_Formalism_MainNotions_BridgeLemma_positive_type_notation_eq
import Theorems.hex_41.hex_08.Thm_Formalism_HermitianLatticeCounting_Final_S7_posTypeBound
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower)
    (hE : X.LowProj) {q₀ : ℕ} (hq : ∀ v, q0At X.I v = q₀) (y : X.I.GA) :
    ‖X.φ y‖ ≤ fdegAll X.I X.σ X.w * (X.e 1).re *
      ∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp X.h q₀ (cartanDistance (X.I.ε v) (y.1 v)))) := by
  have hp : X.I.IsPosType X.e := hX.1.2.2.2.2.2.2.1.2.2.2.1
  have he : ‖X.e y.2‖ ≤ (X.e 1).re := Formalism.HermitianLatticeCounting.Final.S7.posTypeBound X.I.Gf X.e (positive_type_notation_eq X.I hp) y.2
  have hm : ∀ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖ ≤
      Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp X.h q₀ (cartanDistance (X.I.ε v) (y.1 v)))) := by
    intro v
    obtain ⟨E, hEv⟩ := hE v
    have := coefficient_le_decay_bound D hdec (hX.1.2.2.2.2.1 v) (hX.2.1.1 v) hEv (hX.2.1.2.1 v) (hX.2.2 v) (h1 v) (y.1 v)
    rw [← hq v]
    exact this
  unfold φ phe phOf
  rw [norm_mul, norm_mul, norm_star, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg X.fdegAll_nonneg]
  calc fdegAll X.I X.σ X.w * (∏ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖) * ‖X.e y.2‖
      ≤ fdegAll X.I X.σ X.w * (∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp X.h q₀ (cartanDistance (X.I.ε v) (y.1 v))))) *
          (X.e 1).re := by
        have := X.fdegAll_nonneg
        gcongr with v _
        exact hm v
    _ = fdegAll X.I X.σ X.w * (X.e 1).re *
        ∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp X.h q₀ (cartanDistance (X.I.ε v) (y.1 v)))) := by ring
end Formalism.MainNotions.BridgeLemma.CData
