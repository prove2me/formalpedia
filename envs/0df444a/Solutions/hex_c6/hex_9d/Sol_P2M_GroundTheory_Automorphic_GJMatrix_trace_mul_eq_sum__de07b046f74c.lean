-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum__de07b046f74c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:38.888143+00:00
-- url     : https://prove2.me/submissions/6e7d7ffd-f52f-45ec-95ff-0ba8d90114e5

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Theorems.hex_41.hex_51.Thm_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {R : Type*} [CommRing R] (x y : Matrix (Fin n) (Fin n) R) :
    trace (y * x) = ∑ p, matrixCoordT y p * matrixCoord x p := by
  rw [trace_mul_comm, trace_mul_eq_sum]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
end GroundTheory.Automorphic.GJMatrix
