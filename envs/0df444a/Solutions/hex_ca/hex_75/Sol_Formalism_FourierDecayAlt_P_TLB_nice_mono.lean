-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLB.nice_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:08.166955+00:00
-- url     : https://prove2.me/submissions/e18b0448-02a6-4ab5-b854-2e4bb5dfc05d

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TLB
theorem _root_.solution {Bs : B.RealPlaceData k r Wp Wq} {ε ε' : ℝ} {F : B.Mat k r → (Wq →L[ℂ] Wp)} (h : JC.NiceCoef Bs ε F)
    (hε : ε' ≤ ε) : JC.NiceCoef Bs ε' F := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun g hg hne => hε.trans (h3 g hg hne)⟩
end Formalism.FourierDecayAlt.P.TLB
