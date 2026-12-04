-- Prove2me | solution 1 for GlobalTheory.UU.KModel.hasGen_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:39.192561+00:00
-- url     : https://prove2.me/submissions/26d13c72-90ae-41c4-95fb-ac2738fee21a

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
import Theorems.hex_9d.hex_6a.Thm_GlobalTheory_KerPow_gen_transfer
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
namespace GlobalTheory.UU.KModel
theorem _root_.solution (φ : K → (Y ⟶ X)) (ε : K → ℤ) (n : ℕ) :
    KerPow.HasGen (lbPow L n) φ ε ↔ KerPow.HasGen L φ (fun k => n * ε k) := by
  have mem : ∀ (j : K → PUnit.{1} → L.ι) (y : Y), y ∈ LB.wchart (lbPow L n) φ j ↔ y ∈ LB.wchart L φ (fun k => j k ⟨⟩) :=
    fun j y => ⟨fun h => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (Set.mem_iInter.1 h k) ⟨⟩,
      fun h => Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 h k⟩
  have key : ∀ (i j : K → PUnit.{1} → L.ι) (y : Y), y ∈ LB.wchart (lbPow L n) φ i → y ∈ LB.wchart (lbPow L n) φ j →
      gm (𝟙 Y) y (LB.wchart (lbPow L n) φ i ⊓ LB.wchart (lbPow L n) φ j) ((LB.LinComb (lbPow L n) φ ε).g i j) =
      gm (𝟙 Y) y (LB.wchart L φ (fun k => i k ⟨⟩) ⊓ LB.wchart L φ (fun k => j k ⟨⟩))
        ((LB.LinComb L φ (fun k => n * ε k)).g (fun k => i k ⟨⟩) (fun k => j k ⟨⟩)) := by
    intro i j y hi hj
    refine (gm_linComb (lbPow L n) φ ε (𝟙 Y) y i j hi hj).trans
      (Eq.trans ?_ (gm_linComb L φ (fun k => n * ε k) (𝟙 Y) y (fun k => i k ⟨⟩) (fun k => j k ⟨⟩) ((mem i y).1 hi) ((mem j y).1 hj)).symm)
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zpow_mul, zpow_natCast]
    exact congrArg (· ^ ε k) ((gm_linComb L (fun _ : PUnit.{1} => 𝟙 X) (fun _ => (n : ℤ)) (𝟙 Y ≫ φ k) y (i k) (j k)
      (Set.mem_iInter.1 hi k) (Set.mem_iInter.1 hj k)).trans (by
        rw [Fintype.prod_unique, Category.comp_id, zpow_natCast]))
  constructor
  · exact KerPow.gen_transfer (M := LB.LinComb (lbPow L n) φ ε) (M' := LB.LinComb L φ (fun k => n * ε k))
      (fun j k _ => j k) (fun j y hy => (mem _ y).2 hy)
      fun i j y hi hj => (key (fun k _ => i k) (fun k _ => j k) y ((mem _ y).2 hi) ((mem _ y).2 hj)).symm
  · exact KerPow.gen_transfer (M' := LB.LinComb (lbPow L n) φ ε) (M := LB.LinComb L φ (fun k => n * ε k))
      (fun j k => j k ⟨⟩) (fun j y hy => (mem _ y).1 hy) fun i j y hi hj => key i j y hi hj
end GlobalTheory.UU.KModel
