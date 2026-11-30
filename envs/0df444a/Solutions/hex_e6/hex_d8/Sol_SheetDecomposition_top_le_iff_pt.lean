-- Prove2me | solution 1 for SheetDecomposition.top_le_iff_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:20.406122+00:00
-- url     : https://prove2.me/submissions/df67716a-b2b0-4d18-9c4b-6e930b6f8627

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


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
open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.TB.ValAt
namespace SheetDecomposition
theorem _root_.solution {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (q : Sp ℂ) : ⊤ ≤ x ⁻¹ᵁ U ↔ x q ∈ U := by
  refine ⟨fun h => h (x := q) trivial, fun h q' _ => ?_⟩
  have : q' = q := Subsingleton.elim (α := PrimeSpectrum ℂ) q' q
  rw [this]
  exact h
end SheetDecomposition
