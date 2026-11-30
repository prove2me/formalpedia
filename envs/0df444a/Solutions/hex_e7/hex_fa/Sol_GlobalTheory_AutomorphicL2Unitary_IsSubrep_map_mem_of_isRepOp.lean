-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.IsSubrep.map_mem_of_isRepOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:49:54.722037+00:00
-- url     : https://prove2.me/submissions/f8384dfa-d6c2-43c9-819c-1ae1e86c4ca1

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
variable [CompleteSpace H] [TopologicalSpace G]
variable [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}
omit [TopologicalSpace G]
namespace GlobalTheory.AutomorphicL2Unitary
namespace IsSubrep
theorem _root_.solution (hW : IsSubrep π W) {T : H →L[ℂ] H} (hT : IsRepOp π μ f T) {v : H}
    (hv : v ∈ W) : T v ∈ W := by
  have := hW.completeSpace
  rw [(hT v).2, show (fun g => f g • π g v) = fun g => W.subtypeₗᵢ (f g • hW.rep g ⟨v, hv⟩) from rfl,
    W.subtypeₗᵢ.integral_comp_comm]
  exact Subtype.property _
end IsSubrep
end GlobalTheory.AutomorphicL2Unitary
