-- Prove2me | solution 1 for GlobalTheory.TwistBC.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:32.775941+00:00
-- url     : https://prove2.me/submissions/cc7cb5a4-4c8b-460b-9ade-5afa16819c94

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_f9.hex_83.Thm_GlobalTheory_AbLaw_SecBC_gs_sum
import Theorems.hex_97.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_gs_sum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_52.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
open GlobalTheory GlobalTheory.TwistBC
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.TwistBC
theorem _root_.solution (hL : L.IsLB) {φ : K → (Y ⟶ X)} {ε : K → ℤ} {m : ℕ} (s : LB.Sec (LB.LinComb L φ ε))
    (a : Fin m → Γ(Y, ⊤)) (b : Fin m → LB.Sec (LB.LinComb L φ ε)) :
    Comb s a b ↔ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      sval s r z J = ∑ i, gs r z ⊤ (a i) * sval (b i) r z J := by
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : K → L.ι), r z ∈ LB.wchart L φ j →
      gs r z (LB.wchart L φ j) (∑ i, rs Y le_top (a i) * (b i).f j) =
        ∑ i, gs r z ⊤ (a i) * gs r z (LB.wchart L φ j) ((b i).f j) := fun Z r z j hm => by
    rw [gs_sum r z _ hm]
    exact Finset.sum_congr rfl fun i _ => (gs_mul r z _ hm _ _).trans (congrArg (· * _) (gs_res r z le_top hm _))
  constructor
  · intro h Z r z J hJ
    exact (congrArg (gs r z _) (h _)).trans (key Z r z _ (hJ.mem φ r))
  · intro h j
    refine fn_ext fun y hy => ?_
    choose I hI using fun χ : Y ⟶ X => exists_chart hL (χ y)
    have hI' : Good L y I := hI
    refine (sec_trans s (𝟙 Y) y hy (hI'.mem φ (𝟙 Y))).trans (Eq.trans ?_ (key _ (𝟙 Y) y j hy).symm)
    refine (congrArg (_ * ·) (h _ (𝟙 Y) y I hI')).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sec_trans (b i) (𝟙 Y) y hy (hI'.mem φ (𝟙 Y))]
    exact mul_left_comm _ _ _
end GlobalTheory.TwistBC
