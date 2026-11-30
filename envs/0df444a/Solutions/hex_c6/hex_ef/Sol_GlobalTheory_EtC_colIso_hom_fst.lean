-- Prove2me | solution 1 for GlobalTheory.EtC.colIso_hom_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:28.257478+00:00
-- url     : https://prove2.me/submissions/3887e152-0282-4055-b595-5a46a91225ac

import Mathlib
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockGLMap
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
import Theorems.hex_7a.hex_88.Thm_GlobalTheory_EtC_twIso_hom_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution (P : PSh) {N : ℕ} (V₀ : disc.obj P ⟶ ofCat (glCat N)) :
    (colIso P V₀).hom ≫ pullback.fst V₀ (PGL.pr N) = ptimes.fst P (Fib N) := by
  rw [colIso, Iso.trans_hom, Category.assoc, twIso_hom_fst]
  rfl
end GlobalTheory.EtC
