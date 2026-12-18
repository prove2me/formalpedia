-- Prove2me | solution 1 for GlobalTheory.NefSectionGrowth.growth_le_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:52:47.459481+00:00
-- url     : https://prove2.me/submissions/4bb0bab5-d6fd-45c5-8c79-b733143fe4bf

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_f7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersection
import Theorems.hex_56.hex_14.Thm_GlobalTheory_NefSectionGrowth_isProjOver_strHom
import Theorems.hex_60.hex_50.Thm_GlobalTheory_NefSectionGrowth_toENat_rank_H0_nsmul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_33.hex_35.Thm_GlobalTheory_ConstTan_IsJet_const_mul
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_a1.hex_94.Thm_GlobalTheory_Published_NefRiemannRoch_tendsto
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_ShFam_Pad_IsBetti_const_mul
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_ThetaRational_growth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_topSelf_def
import Theorems.hex_a5.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_growth
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NefSectionGrowth
namespace GlobalTheory.NefSectionGrowth
theorem _root_.solution (hN : GlobalTheory.Published.NefNumerics) (F : Type) [Field F] [NumberField F] (Y : Var F)
    (Δ : Y.Dv) (hΔ : Y.nef Δ) :
    growth Y.dim (fun τ => Cardinal.toENat (Module.rank F (Y.H0 (τ • Δ)))) ≤
      ENNReal.ofReal (Y.inter fun _ => Δ : ℝ) := by
  have ht := hN.2.2.tendsto (isProjOver_strHom Y) Y.topologicalKrullDim_eq hΔ
  have hf : (0 : ℝ) < (Y.dim.factorial : ℝ) := by positivity
  have hi : ((Y.inter fun _ => Δ : ℤ) : ℝ) = (topSelfIntersection F (Y.lb Δ) Y.dim : ℝ) := by
    rw [topSelf_def]; rfl
  have h2 := ENNReal.tendsto_ofReal (ht.const_mul (Y.dim.factorial : ℝ))
  rw [mul_div_cancel₀ _ hf.ne', ← hi] at h2
  refine le_of_eq (Tendsto.limsup_eq (h2.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [toENat_rank_H0_nsmul, ENat.toENNReal_coe, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, mul_div_assoc]
end GlobalTheory.NefSectionGrowth
