-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.isClosedEmbedding_blkGL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:04.460336+00:00
-- url     : https://prove2.me/submissions/0bda4a6a-0ca0-4504-87d9-1b07f9e0ac78

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_7d.hex_18.Thm_GlobalTheory_BCT_KapMul_blkHom_leftInverse
import Theorems.hex_54.hex_d2.Thm_GlobalTheory_BCT_KapMul_isClosedEmbedding_unitsMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {R : Type} [CommRing R] {n a b : ℕ}
variable (h : Matrix (Fin n) (Fin a ⊕ Fin b) R) (h' : Matrix (Fin a ⊕ Fin b) (Fin n) R) (h1 : h * h' = 1)
    (h2 : h' * h = 1)
theorem solution [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    Topology.IsClosedEmbedding (blkGL h h' h1 h2) := by
  refine (isClosedEmbedding_unitsMap (blkHom h h' h1 h2).toRingHom.toMonoidHom ?_).comp
    Homeomorph.prodUnits.symm.isClosedEmbedding
  refine (blkHom_leftInverse h h' h1 h2).isClosedEmbedding ?_ ?_
  · have : Continuous fun z : Matrix (Fin n) (Fin n) R => h' * z * h :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (continuous_matrix fun i j => this.matrix_elem _ _).prodMk (continuous_matrix fun i j => this.matrix_elem _ _)
  · exact (continuous_const.matrix_mul (continuous_fst.matrix_fromBlocks continuous_const continuous_const
      continuous_snd)).matrix_mul continuous_const
