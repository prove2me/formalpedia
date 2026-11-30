-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.IsSubrep.coe_repOp_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:00:09.931134+00:00
-- url     : https://prove2.me/submissions/3e22df2c-2b0c-45f7-b137-aa6e20a0ae1c

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_map_mem_of_isRepOp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_OpTrace_IsRepOp_repOp_eq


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
theorem _root_.solution (hW : IsSubrep π W) {T : H →L[ℂ] H} (hT : IsRepOp π μ f T) :
    IsRepOp hW.rep μ f (repOp hW.rep μ f) ∧ ∀ v : W, (repOp hW.rep μ f v : H) = T v := by
  have := hW.completeSpace
  have h : IsRepOp hW.rep μ f ((T.comp W.subtypeL).codRestrict W fun v => hW.map_mem_of_isRepOp hT v.2) := by
    intro v
    have hi : Integrable (fun g => f g • hW.rep g v) μ :=
      (W.subtypeₗᵢ.lipschitz.integrable_comp_iff_of_antilipschitz W.subtypeₗᵢ.antilipschitz (map_zero _)).1 (hT v).1
    exact ⟨hi, Subtype.ext ((hT v).2.trans (W.subtypeₗᵢ.integral_comp_comm fun g => f g • hW.rep g v))⟩
  rw [h.repOp_eq]
  exact ⟨h, fun _ => rfl⟩
end IsSubrep
end GlobalTheory.AutomorphicL2Unitary
