-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_MuPointVanish_objects_line_452200372630
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:17.810429+00:00
-- url     : https://prove2.me/submissions/a4a343f1-8a79-4dd8-8cb8-8581c8e242a0

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_9e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelPointSteps
import Theorems.hex_8d.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_exists_hodgeFrame_109121d49e7a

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
variable [DecidableEq Ψ] {D : ComponentDataHodge II Ψ K ι Ω E}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace MuPointVanish
theorem _root_.solution :
    Nonempty (PlueckerData LineFlag.DL) ∧ ∃ b : Unit → Fin LineFlag.DL.N → (Fin 2 → _), ∀ τ, IsHodgeFrame LineFlag.DL τ (b τ) :=
  ⟨⟨LineFlag.PL⟩, exists_hodgeFrame _⟩
end MuPointVanish
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
