-- Prove2me | Theorems.hex_24.hex_42.Thm_LateralTheory_E_LeafTwPairUniquePf_cup_eq_of_aw
-- name    : LateralTheory.E.LeafTwPairUniquePf.cup_eq_of_aw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:20.948129+00:00
-- url     : https://prove2.me/theorems/2442c5e4-304c-5ea8-a062-c2c76616e47f
-- title:
--   Leaf Tw Pair Unique Pf: cup eq of aw
-- statement:
--   The Leaf Tw Pair Unique Pf construction uses the cup eq of aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairUniquePf.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairUniquePf.lean#L27-L41

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_92.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairUniquePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairUniquePf

theorem LateralTheory.E.LeafTwPairUniquePf.cup_eq_of_aw {R : Type} [CommRing R] {I J K : Cx R} (hc : LateralTheory.E.CupProductRingLaws.LeafCupSpec) (μ μ' : Pair I J K)
    (E : Spc) {n m k : ℤ} (hk : n + m = k)
    (hAW : ∀ (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m)
      (γ γ' : Cocycle ((chains R).obj E) K k), μ.IsAW hk α.1 β.1 γ.1 → μ'.IsAW hk α.1 β.1 γ'.1 →
      CohomologyClass.mk γ = CohomologyClass.mk γ') :
    μ.cup E hk = μ'.cup E hk := by sorry
