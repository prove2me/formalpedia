-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.isNzFamily_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:18.92906+00:00
-- url     : https://prove2.me/submissions/c9e9387d-8b34-43a2-af35-3a45013e72f3

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_2f.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_injective
import Theorems.hex_70.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_mem_lat
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_sum_smul_single
import Theorems.hex_7b.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_single
import Theorems.hex_8c.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_psi_lat
import Theorems.hex_d9.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_psi_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End L V) {I : AddSubgroup V} {r : ℕ} {v : Fin r → V} (hr : 1 ≤ r)
    (hv : IsOFamily ρ I v) (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I) :
    IsNzFamily (lat ρ v I hst) r (fun a => Pi.single a 1) ∧
      familyIndex (lat ρ v I hst) (fun a => Pi.single a 1) = (oSpan ρ v).relIndex I := by
  have hidx : familyIndex (lat ρ v I hst) (fun a => Pi.single a 1) = (oSpan ρ v).relIndex I := by
    rw [familyIndex, ← AddSubgroup.relIndex_map_map_of_injective _ _ (psi_injective hcard ρ v hv.2.1),
      map_psi_span hcard, map_psi_lat hcard ρ hv]
  refine ⟨⟨hr, fun a => ?_, ?_, ?_⟩, hidx⟩
  · rw [mem_lat, psi_single hcard]
    exact hv.1 a
  · rw [Fintype.linearIndependent_iff]
    intro c hc a
    rw [sum_smul_single] at hc
    have := congrFun hc a
    simpa using this
  · have h : familyIndex (lat ρ v I hst) (fun a => Pi.single a 1) ≠ 0 := by
      rw [hidx]
      exact hv.2.2
    exact h
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
