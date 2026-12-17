-- Prove2me | solution 1 for GlobalTheory.Mean4O.WeightHt.card_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:08:08.912708+00:00
-- url     : https://prove2.me/submissions/7b087df0-9657-4450-a7e0-16a6d4c4b306

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSum
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_Mean4O_CoverHt_card_emb
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_b0.hex_bd.Thm_GlobalTheory_TrueGeo_ResidueCard_card_emb
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_residueFieldMap_finite_of_locallyQuasiFinite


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.WeightHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
namespace GlobalTheory.Mean4O.WeightHt
theorem _root_.solution (w : V.G) (hw : IsClosed ({w} : Set V.G)) :
    (Nat.card (V.X.residueField (V.j w) →+* ℂ) : ℝ) ≠ 0 := by
  have hx : IsClosed ({V.π w} : Set Y.X) := by
    have := V.π.isClosedMap _ hw
    rwa [Set.image_singleton] at this
  obtain ⟨_, _⟩ := ExtConj.pts Y _ hx
  have hN : (Nat.card {y : AlgPt Y // below y.1 = V.π w} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hF : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hd : (V.π.residueDegree w : ℝ) ≠ 0 := by
    letI := (V.π.residueFieldMap w).hom.toAlgebra
    haveI : Module.Finite (Y.X.residueField (V.π w)) (V.G.residueField w) :=
      residueFieldMap_finite_of_locallyQuasiFinite V.π _
    exact Nat.cast_ne_zero.2 (Module.finrank_pos (R := Y.X.residueField (V.π w)) (M := V.G.residueField w)).ne'
  rw [CoverHt.card_emb V w hw]
  exact mul_ne_zero hF (mul_ne_zero hd hN)
end GlobalTheory.Mean4O.WeightHt
