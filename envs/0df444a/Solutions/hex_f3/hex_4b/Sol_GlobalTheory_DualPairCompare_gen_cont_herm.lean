-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.gen_cont_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:43.107448+00:00
-- url     : https://prove2.me/submissions/49e3c7ff-5a1e-4914-b244-2a361d3b5abf

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
variable {M N : Type} [AddCommGroup M] [TopologicalSpace M] [AddCommGroup N] [TopologicalSpace N]
namespace GlobalTheory.DualPairCompare
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {a b : ℕ} (σ : R →+* R)
    (hσ : Continuous σ) (Ji : Matrix (Fin a) (Fin a) R) (K : Matrix (Fin b) (Fin b) R) (ξ : R) :
    Continuous fun p : Matrix (Fin a) (Fin b) R × Matrix (Fin a) (Fin b) R =>
      ξ * Matrix.trace ((Ji * Formalism.UG.cT σ p.2ᵀ * K)ᵀᵀ * p.1ᵀ) :=
  continuous_const.mul
    (((continuous_const.matrix_mul (continuous_snd.matrix_transpose.matrix_map
      hσ).matrix_transpose).matrix_mul continuous_const).matrix_transpose.matrix_transpose.matrix_mul
        continuous_fst.matrix_transpose).matrix_trace
end GlobalTheory.DualPairCompare
