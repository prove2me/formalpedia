-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:32.759341+00:00
-- url     : https://prove2.me/submissions/ff90ff62-a1a5-4628-b61f-b3f5ddd3a98a

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_d9.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_sup_le_of_mul_mem_659c824513c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution {A : Type*} [CommRing A] {I W : Ideal A} {f g s s' : A} (hs : s ∉ W)
    (hs' : s' ∉ W) (hsg : s * g ∈ I ⊔ Ideal.span {f}) (hsf : s' * f ∈ I ⊔ Ideal.span {g})
    (hW : W ∈ (I ⊔ Ideal.span {f}).minimalPrimes) : W ∈ (I ⊔ Ideal.span {g}).minimalPrimes :=
  ⟨⟨hW.1.1, sup_le_of_mul_mem hW.1.1 hs hsg hW.1.2⟩, fun _ hQ hQW =>
    hW.2 ⟨hQ.1, sup_le_of_mul_mem hQ.1 (fun h => hs' (hQW h)) hsf hQ.2⟩ hQW⟩
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
