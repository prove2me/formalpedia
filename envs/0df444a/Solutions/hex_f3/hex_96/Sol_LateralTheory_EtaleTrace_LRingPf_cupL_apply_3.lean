-- Prove2me | solution 3 for LateralTheory.EtaleTrace.LRingPf.cupL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:10:31.506284+00:00
-- url     : https://prove2.me/submissions/2018239a-e880-4c74-8ea5-acd07ae9a88e

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable (l : ℕ) [Fact l.Prime]
variable (E : Spc) {n m r : ℤ} (h : n + m = r)
theorem solution (hB : A11) (x : Hl l E n 0) (y : Hl l E m 0) (j : ℕ) :
    (cupL l E h hB x y).1 j = Ht.cast h (add_zero 0) (cup (l ^ j) (show Ht (l ^ j) E n 0 from x.1 j)
      (show Ht (l ^ j) E m 0 from y.1 j)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cupL; try unfold Ht.cast; try unfold add_zero; first | rfl | simp_all | ring | omega | grind | aesop)
