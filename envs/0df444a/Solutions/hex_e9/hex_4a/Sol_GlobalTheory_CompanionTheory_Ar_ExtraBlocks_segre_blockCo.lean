-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExtraBlocks.segre_blockCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:26:28.079645+00:00
-- url     : https://prove2.me/submissions/1a2225c5-1f28-464f-8753-4b78ebb948d7

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_cd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeChartSpanStatement
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_14.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExtraBlocks
variable {K A : Type} (J : K → Type) (κ : Type) (n : A → ℕ)
variable {J κ n} {Ω : Type} [Field Ω] [Fintype K] [Fintype A]
namespace GlobalTheory.CompanionTheory.Ar.ExtraBlocks
theorem _root_.solution (y : (Σ k, J k) → Ω) (x : κ → Ω) (z : ∀ a, Fin (n a) → Ω)
    (c : (k : K ⊕ Option A) → BJ J κ n k) :
    ∏ k, blockCo J κ n y x z ⟨k, c k⟩ =
      x (c (.inr none)) * ((∏ k, y ⟨k, c (.inl k)⟩) * ∏ a, z a (c (.inr (some a)))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_option]
  show (∏ k, y ⟨k, c (.inl k)⟩) * (x (c (.inr none)) * ∏ a, z a (c (.inr (some a)))) = _
  ring
end GlobalTheory.CompanionTheory.Ar.ExtraBlocks
