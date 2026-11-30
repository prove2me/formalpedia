-- Prove2me | Theorems.hex_00.hex_c4.Thm_LateralTheory_E_LeafExtTensPf_exact_lift
-- name    : LateralTheory.E.LeafExtTensPf.exact_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:13.07213+00:00
-- url     : https://prove2.me/theorems/00c4eac3-bf80-508b-aa6d-204fbe3cdd2e
-- title:
--   Leaf Ext Tens Pf: exact lift
-- statement:
--   The Leaf Ext Tens Pf construction uses the exact lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L23-L34

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf
variable {C : Type*} [Category C] [Abelian C]

theorem LateralTheory.E.LeafExtTensPf.exact_lift {S T L : CochainComplex C ℤ} (ι : S ⟶ T) [∀ n, Mono (ι.f n)] [∀ n, Injective (L.X n)]
    (u : S ⟶ L) (g0 : T ⟶ L) (H : Homotopy u (ι ≫ g0)) : ∃ g : T ⟶ L, ι ≫ g = u := by sorry
