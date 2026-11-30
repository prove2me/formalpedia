-- Prove2me | solution 1 for GlobalTheory.PBFc.evD_crossT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:28.418484+00:00
-- url     : https://prove2.me/submissions/d5a13cca-d22d-4e67-9ac4-fe6d8e8e6999

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_cd.hex_c7.Thm_GlobalTheory_PBFc_evD_eq
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_PBFc_evT_crossT_xv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
variable {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc} (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B)
  {I J K : Cx R} (μ : Pair I J K) {n m k : ℤ} (hk : n + m = k) (α : Cochain ((chains R).obj E) I n)
  (z : Cochain ((chains R).obj B) J m)
namespace GlobalTheory.PBFc
theorem _root_.solution (w : ℤ) (a b : ℕ) (U : Scheme.{0}) (y : BSx (twX E V) a b U) :
    evD (crossT V ℓ μ hk α z) w a b U y = sg (m * a) • xv μ α z w a b (baseS V y) (vertS V ℓ y) := by
  by_cases h : -((a + b : ℕ) : ℤ) + k = w
  · rw [evD_eq _ _ _ _ h, evT_crossT_xv]
  · rw [evD, dif_neg h, xv, dif_neg (by push_cast at h; omega), smul_zero]
end GlobalTheory.PBFc
