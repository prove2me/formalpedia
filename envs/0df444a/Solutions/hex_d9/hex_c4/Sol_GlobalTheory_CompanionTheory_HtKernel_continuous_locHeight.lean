-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.continuous_locHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:29.420832+00:00
-- url     : https://prove2.me/submissions/bc814571-5afb-42cf-bbc4-1b0ffe86cbf7

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution : Continuous (locHeight : GL (Fin n) E → ℝ) := by
  have hc : Continuous fun g : GL (Fin n) E => (Finset.univ.sup fun p : Fin n × Fin n =>
      max ‖(g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊
        ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊ : NNReal) := by
    refine Continuous.finset_sup_apply (s := Finset.univ) (f := fun (p : Fin n × Fin n) (g : GL (Fin n) E) =>
      max ‖(g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊
        ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊) fun p _ => ?_
    refine Continuous.max ?_ ?_
    · exact continuous_nnnorm.comp (Continuous.matrix_elem Units.continuous_val _ _)
    · exact continuous_nnnorm.comp (Continuous.matrix_elem Units.continuous_coe_inv _ _)
  exact continuous_const.max (NNReal.continuous_coe.comp hc)
end GlobalTheory.CompanionTheory.HtKernel
