-- Prove2me | solution 1 for GlobalTheory.RestrMeas.iUnion_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:14.300166+00:00
-- url     : https://prove2.me/submissions/23f70990-71c0-42a0-8f8c-9e8e6fcceeb2

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
namespace GlobalTheory.RestrMeas
theorem _root_.solution (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) (S₀ : Finset V) :
    ⋃ S : {S : Finset V // S₀ ⊆ S}, {x | ∀ v ∉ S.1, pf v x ∈ K v} = univ := by
  classical
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨T, hT⟩ := exists_finset_of_eventually (hX x)
  exact mem_iUnion.2 ⟨⟨S₀ ∪ T, Finset.subset_union_left⟩, fun v hv => hT v fun h' => hv (Finset.mem_union_right _ h')⟩
end GlobalTheory.RestrMeas
