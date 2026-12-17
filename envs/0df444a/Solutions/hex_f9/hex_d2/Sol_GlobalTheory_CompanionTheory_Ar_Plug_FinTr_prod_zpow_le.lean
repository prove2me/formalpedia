-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.FinTr.prod_zpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:05.787634+00:00
-- url     : https://prove2.me/submissions/d46c183e-e1f5-4122-87ea-86623e026edd

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinTr
namespace GlobalTheory.CompanionTheory.Ar.Plug.FinTr
theorem _root_.solution {R : Type} [Fintype R] (S rec : R → ℝ) (n : R → ℤ) (C : ℝ) (hS : ∀ r, 0 < S r)
    (hr : ∀ r, 0 < rec r) (h : ∀ r, |Real.log (S r) - Real.log (rec r)| ≤ C) :
    ∏ r, S r ^ n r ≤ (∏ r, rec r ^ n r) * Real.exp ((∑ r, |(n r : ℝ)|) * C) := by
  have key : ∀ r ∈ (Finset.univ : Finset R), S r ^ n r ≤ rec r ^ n r * Real.exp (|(n r : ℝ)| * C) := by
    intro r _
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, Real.rpow_def_of_pos (hS r), Real.rpow_def_of_pos (hr r),
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (n r : ℝ) * (Real.log (S r) - Real.log (rec r)) ≤ |(n r : ℝ)| * C := by
      calc (n r : ℝ) * (Real.log (S r) - Real.log (rec r))
          ≤ |(n r : ℝ) * (Real.log (S r) - Real.log (rec r))| := le_abs_self _
        _ = |(n r : ℝ)| * |Real.log (S r) - Real.log (rec r)| := abs_mul _ _
        _ ≤ |(n r : ℝ)| * C := mul_le_mul_of_nonneg_left (h r) (abs_nonneg _)
    linarith
  calc ∏ r, S r ^ n r ≤ ∏ r, rec r ^ n r * Real.exp (|(n r : ℝ)| * C) :=
        Finset.prod_le_prod (fun r _ => (zpow_pos (hS r) _).le) key
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
end GlobalTheory.CompanionTheory.Ar.Plug.FinTr
