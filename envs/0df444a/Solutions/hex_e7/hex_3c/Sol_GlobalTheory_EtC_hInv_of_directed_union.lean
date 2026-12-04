-- Prove2me | solution 1 for GlobalTheory.EtC.hInv_of_directed_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:24:43.234704+00:00
-- url     : https://prove2.me/submissions/32b7f7b0-ee7a-4872-bed1-c416d1027659

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfFilteredColimitStatement
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnion
import Theorems.hex_71.hex_27.Thm_GlobalTheory_UnionHInv_cocone_isColimit
import Theorems.hex_be.hex_b9.Thm_GlobalTheory_T_etaleHomotopyInvariantTwists_of_filtered_colimit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory.UnionHInv
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (S : ι → Subalgebra ℤ A), Monotone S → (∀ a, ∃ i, a ∈ S i) → (∀ i, IsUnit (q : S i)) → (∀ i, HInv q (S i)) → HInv q A := by
  intro q _ A _ ι _ _ _ S hS hcov hu hH
  obtain ⟨hc⟩ := cocone_isColimit S hS hcov
  exact GlobalTheory.T.etaleHomotopyInvariantTwists_of_filtered_colimit q ι (diag S hS) (cocone S hS) hc hu hH
end GlobalTheory.EtC
