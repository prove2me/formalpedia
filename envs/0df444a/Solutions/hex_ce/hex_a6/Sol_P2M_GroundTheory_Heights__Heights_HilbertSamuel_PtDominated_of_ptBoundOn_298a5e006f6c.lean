-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:43.468703+00:00
-- url     : https://prove2.me/submissions/bab2b8b2-7d97-4640-afa2-9a3b0c8013ae

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PtDominated
theorem _root_.solution {y : (Σ k, ι k) → Ω} {M L' : HermLine ι} {n : ℕ}
    {U : Set ((Σ k, ι k) → ℂ)} {c : ℝ} {f f' : Ω} (hB : PtBoundOn y M L' n U c f f') :
    ∀ z ∈ U, IndefiniteRowSideFullHecke.HilbertSamuel.PtDominated y (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).a
      (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).a (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).h (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).h
      c f f' z := by
  intro z hz g h g' h' ⟨dg, dh, hg, hh, hd, _, he⟩ ⟨dg', dh', hg', hh', hd', _, he'⟩ h0 h0'
  exact hB dg dh dg' dh' g h g' h' hg hh (fun k ↦ by rw [hd k, hpow_a_apply]) he hg' hh'
    (fun k ↦ by rw [hd' k, hpow_a_apply]) he' z hz h0 h0'
end PtDominated
end GroundTheory.Heights₂.Heights.HilbertSamuel
