-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.exists_frame_KY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:42:51.043901+00:00
-- url     : https://prove2.me/submissions/3f398621-0831-4569-96a2-9e1383ecf0c9

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_ab.hex_77.Thm_GlobalTheory_ProjVar_Var_omega0_ne_zero
import Theorems.hex_9f.hex_99.Thm_GlobalTheory_ProjVar_Var_isDivOfForm_KY
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_Cartier_isFreeGen_formOf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (x : Y.X) : ∃ (U : Y.X.Opens) (hx : x ∈ U)
    (ω : TopForm.FormsOn Y.str Y.dim U) (g : Y.Fnˣ), TopForm.IsFrame ω ∧
      Y.omega0 = (g : Y.Fn) • formOf U (gen_mem hx) ω ∧ ∀ y ∈ U, Y.KY.IsEqn y g := by
  obtain ⟨U, ω, hx, hω⟩ := TopForm.exists_isFrame Y.str Y.dim x
  obtain ⟨c, hc⟩ := (isFreeGen_formOf (gen_mem hx) hω).2 Y.omega0
  have h0 : c ≠ 0 := fun e => Y.omega0_ne_zero (by rw [← hc, e]; exact zero_smul _ _)
  exact ⟨U, hx, ω, Units.mk0 c h0, hω, hc.symm,
    fun y hy => Y.isDivOfForm_KY U ω hω y hy _ hc.symm⟩
end GlobalTheory.ProjVar.Var
