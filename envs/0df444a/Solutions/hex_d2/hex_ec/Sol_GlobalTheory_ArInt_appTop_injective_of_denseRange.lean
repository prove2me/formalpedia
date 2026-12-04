-- Prove2me | solution 1 for GlobalTheory.ArInt.appTop_injective_of_denseRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:17:48.132129+00:00
-- url     : https://prove2.me/submissions/e8fef7fc-feb6-41a5-8f75-3cb95f1f955e

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt
namespace GlobalTheory.ArInt
theorem _root_.solution {Z W : Scheme.{0}} [IsReduced Z] (φ : W ⟶ Z)
    (h : DenseRange φ) : Function.Injective φ.appTop.hom := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hne0
  have hne : Z.basicOpen a ≠ ⊥ := fun h0 => hne0 ((basicOpen_eq_bot_iff a).1 h0)
  obtain ⟨w, hw⟩ := h.exists_mem_open (Z.basicOpen a).isOpen
    (Set.nonempty_iff_ne_empty.2 fun e => hne (Opens.ext e))
  have e : φ ⁻¹ᵁ Z.basicOpen a = W.basicOpen (φ.appTop.hom a) := Scheme.preimage_basicOpen_top φ a
  have hw' : w ∈ W.basicOpen (φ.appTop.hom a) := e ▸ hw
  rw [ha, Scheme.basicOpen_zero] at hw'
  exact hw'
end GlobalTheory.ArInt
