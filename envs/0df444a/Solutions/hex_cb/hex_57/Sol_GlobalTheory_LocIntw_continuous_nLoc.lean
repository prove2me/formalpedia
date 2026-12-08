-- Prove2me | solution 1 for GlobalTheory.LocIntw.continuous_nLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:44:56.633833+00:00
-- url     : https://prove2.me/submissions/38f3ec53-46bb-461e-af1b-6946b0b29dd0

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {R' : Type} [CommRing R'] [Algebra F R']
variable (hQ : Q = StdUnn.blk4 0 1 (-1) 0)
include hQ
namespace GlobalTheory.LocIntw
theorem _root_.solution [TopologicalSpace R] [IsTopologicalRing R] [FiniteDimensional F E] :
    Continuous (nLoc R σ hQ (n := n)) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (R ⊗[F] E) := IsModuleTopology.isTopologicalRing R _
  rw [(isEmbedding_matHom R σ Q).continuous_iff, Units.continuous_iff]
  constructor
  · exact ((continuous_const.matrix_fromBlocks continuous_subtype_val continuous_const continuous_const).matrix_submatrix
      _ _ : Continuous fun b : HermR R σ n => StdUnn.blk4 1 b.1 0 1)
  · exact ((continuous_const.matrix_fromBlocks continuous_subtype_val.neg continuous_const continuous_const).matrix_submatrix
      _ _ : Continuous fun b : HermR R σ n => StdUnn.blk4 1 (-b.1) 0 1)
end GlobalTheory.LocIntw
