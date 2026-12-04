-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.mMap_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:22:32.179332+00:00
-- url     : https://prove2.me/submissions/e83458ae-f257-4279-8e13-42f2b302ad40

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_91.hex_cf.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_continuous_block3_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution {X : Type*} [TopologicalSpace X] {f fi : X → Matrix (Fin p) (Fin p) ℂ} {γ : X → B.Mat k ρ}
    (hf : Continuous f) (hfi : Continuous fi) (he : ∀ x, fi x = (f x)ᴴ⁻¹) (hγ : Continuous γ) :
    Continuous (fun x => U.mMap k p ρ (f x) (γ x)) := by
  have e : (fun x => U.mMap k p ρ (f x) (γ x)) =
      fun x => U.blk3 0 0 (fi x * G.wMat p) 0 (γ x) 0 (G.wMat p * f x) 0 0 := by
    funext x; rw [he]; rfl
  rw [e]
  exact Formalism.FourierDecayAlt.P.Dx2.SplitF.continuous_block3_matrix continuous_const continuous_const (hfi.matrix_mul continuous_const)
    continuous_const hγ continuous_const (continuous_const.matrix_mul hf) continuous_const continuous_const
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
