-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:38:50.582676+00:00
-- url     : https://prove2.me/submissions/1f0b1f07-80df-4724-82e0-20162c74240b

import Mathlib
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
theorem _root_.solution {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) {R : Type} [CommRing R]
    (x : (Σ k, ι k) → R) (V : WedgeVals Pl R) (q : Ψ × Fin (D.N - 1)) (m : Fin (Pl.M q.1 q.2)) :
    genPtR Pl x V ⟨Sum.inr q, m⟩ = X (Sum.inl (Sum.inr q)) *
      ∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q m c) := rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
