-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:58.236523+00:00
-- url     : https://prove2.me/submissions/7f0f2de8-26d2-41ef-9870-5fcf57326d92

import Mathlib
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_ae.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKrullDimMatAct
import Theorems.hex_c3.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_mem_coneAdjoinQ_matAct_09c8c6025344

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
theorem _root_.solution (A : Matrix J J ℚ) (x : J → Ω) :
    coneAdjoinQ (matAct A x) ≤ coneAdjoinQ x :=
  Algebra.adjoin_le (Set.range_subset_iff.mpr fun i => mem_coneAdjoinQ_matAct A x i)
end GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
