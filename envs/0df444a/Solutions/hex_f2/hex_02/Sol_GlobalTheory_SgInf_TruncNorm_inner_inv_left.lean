-- Prove2me | solution 1 for GlobalTheory.SgInf.TruncNorm.inner_inv_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:43.045316+00:00
-- url     : https://prove2.me/submissions/91a560d9-d561-4b94-b95c-e7e1f7a33f97

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
import Theorems.hex_8f.hex_2f.Thm_GlobalTheory_SgInf_TruncNorm_isUnit_det_of_mem
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FormalDegreeHaarQuotient_isUnit_det_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SgInf.TruncNorm
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {σ : Mat k r → (H →L[ℂ] H)}
    (hσ : IsURepOn S σ) {s : Mat k r} (hs : s ∈ S) (u v : H) :
    ⟪σ s⁻¹ u, v⟫_ℂ = ⟪u, σ s v⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] H := ⟨(σ s : H →ₗ[ℂ] H), hσ.2.1 s hs⟩
  have h1 : σ s (σ s⁻¹ u) = u := by
    have := hσ.1.2 s hs _ (hS.2.2.2.2 s hs)
    rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_mem (hS.1 hs)), hσ.1.1] at this
    exact (congrArg (fun T : H →L[ℂ] H => T u) this).symm
  have h2 := L.inner_map_map (σ s⁻¹ u) v
  change ⟪σ s (σ s⁻¹ u), σ s v⟫_ℂ = _ at h2
  rw [← h2, h1]
end GlobalTheory.SgInf.TruncNorm
