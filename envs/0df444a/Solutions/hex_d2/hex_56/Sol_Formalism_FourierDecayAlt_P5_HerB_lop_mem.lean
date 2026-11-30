-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.lop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:09.001034+00:00
-- url     : https://prove2.me/submissions/88793070-1a55-4310-8bea-dc12cd089b7f

import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_27.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePairOfSquareIntegrable
import Theorems.hex_78.hex_1d.Thm_Formalism_FourierDecayAlt_P5_HerB_wop_append_single
import Theorems.hex_5e.hex_fe.Thm_Formalism_FourierDecayAlt_P5_HerB_lop_vanish
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (X : ActualOps k r z z' π π') (μ : Measure (Mt k r)) (l : Lt) :
    ∀ Φ ∈ TopCls X μ, lop X l Φ ∈ TopCls X μ := by
  intro Φ hΦ c hc
  obtain ⟨⟨ε, hε, h0⟩, hw⟩ := hΦ c hc
  refine ⟨⟨ε, hε, lop_vanish X l Φ c hc ε h0⟩, fun w => ?_⟩
  have := hw (w ++ [l])
  rw [wop_append_single] at this
  exact this
end Formalism.FourierDecayAlt.P5.HerB
