-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_Q_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:09.157184+00:00
-- url     : https://prove2.me/submissions/af938a87-0b77-457d-a55f-efc418cdde25

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_5e.hex_cd.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_symm
import Theorems.hex_a2.hex_fa.Thm_Formalism_MainNotions_LeviCoordinates_schur_relation_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {S : Set Hs} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S, pj_Q μ σ d a b a' b') :
    ∀ x ∈ Submodule.span ℂ S, ∀ y ∈ Submodule.span ℂ S, ∀ x' ∈ Submodule.span ℂ S, ∀ y' ∈ Submodule.span ℂ S,
      pj_Q μ σ d x y x' y' := by
  intro x hx y hy
  refine fun x' hx' y' hy' => pj_Q_symm ?_
  refine schur_relation_span (fun a' ha' b' hb' => pj_Q_symm ?_) x' hx' y' hy'
  exact schur_relation_span (fun a ha b hb => hS a ha b hb a' ha' b' hb') x hx y hy
end Formalism.MainNotions.LeviCoordinates
