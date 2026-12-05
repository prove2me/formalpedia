-- Prove2me | solution 1 for GlobalTheory.SplitIndexLocal.final_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:17:57.13278+00:00
-- url     : https://prove2.me/submissions/ae1bfe4a-daa9-4f46-8f10-0ddd38721210

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_a3.hex_f2.Thm_GlobalTheory_SplitIndexLocal_mem_map_iff
import Theorems.hex_0f.hex_86.Thm_GlobalTheory_SplitIndexLocal_mem_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
theorem solution {r : ℕ} (R R' : GL (Fin r) K) (hR : R.1 * R'.1 = 1) (a b a' b' : Fin r → K)
    (ha : a' = R'.1 *ᵥ a) (hb : b' = b ᵥ* R.1) :
    ((∀ i, IsInt O (a' i)) ∧ ∀ i, IsInt O (b' i)) ↔
      a ∈ ((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map
        ((R.1.mulVecLin).restrictScalars O)).toAddSubgroup ∧
      b ∈ ((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map
        (((R'.1)ᵀ.mulVecLin).restrictScalars O)).toAddSubgroup := by
  have hT : (R'.1)ᵀ * (R.1)ᵀ = 1 := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, mem_map_iff _ _ hR, mem_map_iff _ _ hT,
    Matrix.mulVec_transpose, mem_std, mem_std, ha, hb]
