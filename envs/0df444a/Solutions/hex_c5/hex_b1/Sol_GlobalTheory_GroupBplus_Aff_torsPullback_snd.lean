-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.torsPullback_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:49.919939+00:00
-- url     : https://prove2.me/submissions/f6f06069-38da-41b0-898c-aa8414270baf

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution :
    (pullback.snd ((𝟙 G) ^ N : G ⟶ G).left η[G].left : _ ⟶ Sp R) =
      pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom := by
  have hw : η[G].left ≫ G.hom = 𝟙 _ := Over.w η[G]
  calc (pullback.snd ((𝟙 G) ^ N : G ⟶ G).left η[G].left : _ ⟶ Sp R)
      = pullback.snd ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ η[G].left ≫ G.hom := by
        rw [hw]; rfl
    _ = pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ ((𝟙 G) ^ N : G ⟶ G).left ≫ G.hom := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
    _ = _ := by rw [Over.w]
end GlobalTheory.GroupBplus.Aff
