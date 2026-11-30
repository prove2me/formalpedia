-- Prove2me | solution 1 for GlobalTheory.Harm.rowAdd_blockPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:36:39.41108+00:00
-- url     : https://prove2.me/submissions/51746353-84f8-4d5d-97a1-8149f26c9545

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (t : T) {r r' : Fin p ⊕ Fin q} (h : RowLT r r') (s : R)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (col : T → (i : Fin p) → Fin (i.val + 1) → κ)
    (col' : T → (i : Fin q) → Fin (i.val + 1) → κ) :
    rowAdd t r r' s (blockPoly R c c' col col') = blockPoly R c c' col col' := by
  classical
  simp only [blockPoly, map_prod, map_mul, map_pow, ← xForm_single, ← yForm_single,
    rowAdd_det_xForm t _ h, rowAdd_det_yForm t _ h]
end GlobalTheory.Harm
