-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.map_psi_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:18:25.20499+00:00
-- url     : https://prove2.me/submissions/e0d86e41-b620-4f94-aaac-485aa7fabced

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_60.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_int
import Theorems.hex_51.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_mem_oSpan_iff
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_sum_smul_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) :
    (Submodule.span (𝓞 E) (Set.range fun a : Fin r => (Pi.single a 1 : Fin r → E))).toAddSubgroup.map
      (psi ρ v) = oSpan ρ v := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).1 hx
    rw [sum_smul_single]
    change psi ρ v (fun b => (c b : E)) ∈ _
    rw [psi_int hcard]
    exact (mem_oSpan_iff ρ v _).2 ⟨c, rfl⟩
  · intro hy
    obtain ⟨c, rfl⟩ := (mem_oSpan_iff ρ v _).1 hy
    refine ⟨fun b => (c b : E), ?_, psi_int hcard ρ v c⟩
    exact (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).2 ⟨c, sum_smul_single c⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
