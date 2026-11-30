-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_isHomogeneous_6bf20ce0fe16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:12.863071+00:00
-- url     : https://prove2.me/submissions/4e8f15d3-7de5-40a8-9107-72350dc67cf4

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {g : MvPolynomial (Σ _ : Unit, Fin d × Fin (i + 1)) ℤ} {N : ℕ}
    (hg : g.IsHomogeneous N) : (oneBlockLin om i g).IsHomogeneous N := by
  have h : (eval₂ (Int.castRingHom (MvPolynomial (Fin (i + 1)) (𝓞 K))) (fun p ↦ C (om p.2.1) * X p.2.2)
      g).IsHomogeneous (1 * N) := hg.eval₂ _ _ (fun r ↦ ?_) (fun p ↦ ?_)
  · rw [one_mul] at h
    exact h
  · show ((r : MvPolynomial (Fin (i + 1)) (𝓞 K))).IsHomogeneous 0
    rw [← map_intCast (C : 𝓞 K →+* MvPolynomial (Fin (i + 1)) (𝓞 K)) r]
    exact isHomogeneous_C _ _
  · simpa using (isHomogeneous_C (Fin (i + 1)) (om p.2.1)).mul (isHomogeneous_X (𝓞 K) p.2.2)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
