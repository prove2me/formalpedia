-- Prove2me | solution 1 for SheetDecomposition.ballPot_renumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:52:51.310177+00:00
-- url     : https://prove2.me/submissions/ac1ed54b-b58b-4459-be12-79bc4332df82

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace SheetDecomposition
theorem _root_.solution {Ψ' : Type} [Fintype Ψ'] (e : Ψ ≃ Ψ') (q : Ψ × Fin j × Fin j' ≃ Fin n)
    (q' : Ψ' × Fin j × Fin j' ≃ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t, ballPot q t = ballPot q' (fun i => t (σ i)) := by
  refine ⟨q'.symm.trans ((Equiv.prodCongr e.symm (Equiv.refl _)).trans q), fun t => ?_⟩
  have hB : ∀ τ', ballMat q' (fun i => t ((q'.symm.trans
      ((Equiv.prodCongr e.symm (Equiv.refl _)).trans q)) i)) τ' = ballMat q t (e.symm τ') := by
    intro τ'
    ext a b
    simp [ballMat]
  simp only [ballPot, hB]
  congr 1
  exact (Equiv.sum_comp e.symm
    (fun τ => Real.log (1 - (ballMat q t τ)ᴴ * ballMat q t τ).det.re)).symm
end SheetDecomposition
