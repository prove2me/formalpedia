-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.wForm_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:26.263483+00:00
-- url     : https://prove2.me/submissions/a5ce23d9-2b0d-4433-9098-0be0398e14f4

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
variable {C ι : Type} [Fintype C] [Fintype ι] (w : C → ℕ) (G : Matrix ι ι ℂ)
variable {G}
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (hG : Gᵀ = G) (a : C → ι → ℂ) :
    wForm w G (fun c => star (a c)) (fun c => star (a c)) = wForm w G a a := by
  unfold wForm
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_star, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hG]
end GlobalTheory.PeriodClassSum
