-- Prove2me | solution 1 for GlobalTheory.TwistBC.Tr.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:59.522633+00:00
-- url     : https://prove2.me/submissions/f923cb93-b122-42f8-b496-a59021363b1b

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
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
variable {ψ : K' → (Y ⟶ X)} {ε' : K' → ℤ} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {τ σ : Y ⟶ Y}
  (u : LB.Gen (LB.LinComb L (Sum.elim ψ fun k => τ ≫ φ k) (Sum.elim ε' fun k => -ε k)))
namespace GlobalTheory.TwistBC
namespace Tr
theorem _root_.solution (hL : L.IsLB) (h₁ : σ ≫ τ = 𝟙 Y) {m : ℕ} {a : Fin m → Γ(Y, ⊤)}
    (ha : ∀ i, τ.appTop.hom (a i) = a i) {s' : LB.Sec (LB.LinComb L ψ ε')} {s : LB.Sec (LB.LinComb L φ ε)}
    (hs : Tr u s' s) {b' : Fin m → LB.Sec (LB.LinComb L ψ ε')} {b : Fin m → LB.Sec (LB.LinComb L φ ε)}
    (hb : ∀ i, Tr u (b' i) (b i)) : Comb s' a b' ↔ Comb s a b := by
  have e : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) i, gs r z ⊤ (a i) = gs (r ≫ τ) z ⊤ (a i) := fun Z r z i =>
    (congrArg (gs r z ⊤) (ha i)).symm.trans (gs_pull r τ z ⊤ trivial _)
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      ((sval s' r z J = ∑ i, gs r z ⊤ (a i) * sval (b' i) r z J) ↔
        sval s (r ≫ τ) z J = ∑ i, gs (r ≫ τ) z ⊤ (a i) * sval (b i) (r ≫ τ) z J) := fun Z r z J hJ => by
    simp only [hs Z r z J hJ, fun i => hb i Z r z J hJ, e Z r z, ← _root_.mul_assoc, ← Finset.sum_mul,
      Units.mul_left_inj]
  rw [TwistBC.comb_iff hL, TwistBC.comb_iff hL]
  refine ⟨fun h Z r z J hJ => ?_, fun h Z r z J hJ => (key Z r z J hJ).2 (h Z _ z J hJ)⟩
  have := (key Z (r ≫ σ) z J hJ).1 (h Z _ z J hJ)
  rwa [Category.assoc, h₁, Category.comp_id] at this
end Tr
end GlobalTheory.TwistBC
