-- Prove2me | Theorems.hex_44.hex_f2.Thm_LateralTheory_E_LeafConsPfA_map_congr
-- name    : LateralTheory.E.LeafConsPfA.map_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:29.089904+00:00
-- url     : https://prove2.me/theorems/44f28c01-9bb7-54bf-a28b-4771b75544a5
-- title:
--   Leaf Cons Pf A: map congr
-- statement:
--   The Leaf Cons Pf A construction uses the map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L28-L32

import Definitions.hex_da.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepCut
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfA
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut

theorem LateralTheory.E.LeafConsPfA.map_congr {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (c : φ₁ ≫ b = a ≫ φ₂) (c' : φ₁ ≫ b' = a' ≫ φ₂) :
    mappingCone.map φ₁ φ₂ a b c = mappingCone.map φ₁ φ₂ a' b' c' := by sorry
