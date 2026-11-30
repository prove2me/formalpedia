-- Prove2me | Theorems.hex_20.hex_9d.Thm_P2M_GlobalTheory_PBFc_crossT___eq_zero_of_vanish_b3a05fedda96
-- name    : P2M_GlobalTheory_PBFc_crossT___eq_zero_of_vanish_b3a05fedda96
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:20.558792+00:00
-- url     : https://prove2.me/theorems/209dbf07-f6a5-53be-96b8-d43ee90cf41c
-- title:
--   P2 M Global Theory PBFc cross T   eq zero of vanish b3a05fedda96: P2 M Global Theory PBFc cross T   eq zero of vanish b3a05fedda96
-- statement:
--   The P2 M Global Theory PBFc cross T   eq zero of vanish b3a05fedda96 construction uses the P2 M Global Theory PBFc cross T   eq zero of vanish b3a05fedda96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorComplex.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorComplex.lean#L9-L31

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_b5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GagaLineGeneratorComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
open GlobalTheory GlobalTheory.PBFc

theorem P2M_GlobalTheory_PBFc_crossT___eq_zero_of_vanish_b3a05fedda96 {R : Type} [CommRing R] {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc}
    (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B) {I J K : Cx R} (μ : Pair I J K) {n m k : ℤ}
    (hk : n + m = k) (α : Cochain ((chains R).obj E) I n) (z : Cochain ((chains R).obj B) J m) (p : ℤ)
    (hα : ∀ c r hr, p < c → α.v c r hr = 0) (c l t : ℤ)
    (h : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (c, l) = t) (r : ℤ) (hr : t + k = r)
    (hc : p < c) :
    (biChains R (twX E V)).ιTotal (ComplexShape.up ℤ) c l t h ≫ (crossT V ℓ μ hk α z).v t r hr = 0 := by sorry

alias «GlobalTheory».«PBFc».«crossT_ι_eq_zero_of_vanish» := P2M_GlobalTheory_PBFc_crossT___eq_zero_of_vanish_b3a05fedda96
