-- Prove2me | solution 1 for GlobalTheory.Vert.FlagSame.toFPair_eq_of_sameStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:08.40649+00:00
-- url     : https://prove2.me/submissions/46bfb143-d3fb-4949-bd88-3ea2394838e4

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairSameStepsPointEq
import Theorems.hex_e0.hex_39.Thm_GlobalTheory_Vert_FlagSame_step_comm
import Theorems.hex_2d.hex_44.Thm_GlobalTheory_Vert_FlagSame_smallCls_root_eq
import Theorems.hex_4f.hex_fb.Thm_GlobalTheory_Vert_FlagSame_cls_div_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_1d.hex_42.Thm_GlobalTheory_MorAlgTower_step_comm
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option linter.overlappingInstances false
namespace GlobalTheory.Vert.FlagSame
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (E E' : B.X.Modules) (φ : B.GenIso E E') (r : ℕ) (P P' : GlobalTheory.Vert.Model.FlagPair φ r) (i : Fin r), P.fl.SameStep P'.fl i.castSucc → P.fl.SameStep P'.fl i.succ → P.fl'.SameStep P'.fl' i.castSucc → P.fl'.SameStep P'.fl' i.succ → (P.toFPair p).x i = (P'.toFPair p).x i ∧ (P.toFPair p).x' i = (P'.toFPair p).x' i ∧ (P.toFPair p).Dv i = (P'.toFPair p).Dv i := by
  intro O _ _ _ p _ _ _ B E E' φ r P P' i h₀ h₁ h₀' h₁'
  obtain ⟨e₀, he₀⟩ := h₀
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₀', he₀'⟩ := h₀'
  obtain ⟨e₁', he₁'⟩ := h₁'
  have w := GlobalTheory.Vert.FlagSame.step_comm i e₀ e₁ he₀ he₁
  have w' := GlobalTheory.Vert.FlagSame.step_comm i e₀' e₁' he₀' he₁'
  refine ⟨GlobalTheory.Vert.FlagSame.smallCls_root_eq i e₀ e₁ w,
    GlobalTheory.Vert.FlagSame.smallCls_root_eq i e₀' e₁' w', ?_⟩
  exact congrArg GlobalTheory.Vert.Model.toQ
    (GlobalTheory.Vert.FlagSame.cls_div_eq P P' i e₀ e₁ he₁ w e₀' e₁' he₁' w')
end GlobalTheory.Vert.FlagSame
