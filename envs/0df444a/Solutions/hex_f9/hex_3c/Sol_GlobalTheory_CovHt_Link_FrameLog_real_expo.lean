-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.FrameLog.real_expo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T06:50:23.020974+00:00
-- url     : https://prove2.me/submissions/f6945aef-6a24-4134-b0b2-8198cac99e86

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
namespace GlobalTheory.CovHt.Link.FrameLog
theorem _root_.solution {ι : Type} [Fintype ι] (l LH LR U d cM cQ : ι → ℝ) (g r τ nM nQ nab K cM0 cQ0 : ℝ)
    (hM : nM ≠ 0) (hQ : nQ ≠ 0) (hab : nab ≠ 0) (hK : K ≠ 0) (hM0 : cM0 * nab = nM * r) (hQ0 : cQ0 * nab = -nQ)
    (hMx : ∀ x, cM x = nM * (-(U x - r * d x))) (hQx : ∀ x, cQ x = nQ * (-d x)) :
    (∑ x, (-(τ * K * U x)) * l x) / K + ∑ x, (-(τ * U x)) * LR x =
      τ * (cM0 * g + ∑ x, cM x * (l x + LH x)) / nM + 1 * (cQ0 * g + ∑ x, cQ x * (l x + LR x)) / nQ * (τ * r) +
        τ * ∑ x, (-(U x - r * d x)) * (LR x - LH x) := by
  have a1 : cM0 = nM * r / nab := by field_simp; linarith
  have a2 : cQ0 = -nQ / nab := by field_simp; linarith
  have b1 : (∑ x, (-(τ * K * U x)) * l x) / K = ∑ x, (-(τ * U x)) * l x := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by field_simp
  have b2 : τ * (cM0 * g + ∑ x, cM x * (l x + LH x)) / nM =
      τ * r / nab * g + ∑ x, τ * (-(U x - r * d x)) * (l x + LH x) := by
    rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div, a1]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun x _ => by rw [hMx]; field_simp
  have b3 : 1 * (cQ0 * g + ∑ x, cQ x * (l x + LR x)) / nQ * (τ * r) =
      -(τ * r / nab * g) + ∑ x, τ * r * (-d x) * (l x + LR x) := by
    rw [one_mul, add_div, add_mul, Finset.sum_div, Finset.sum_mul, a2]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun x _ => by rw [hQx]; field_simp
  rw [b1, b2, b3, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∑ x, (-(τ * U x) * l x + -(τ * U x) * LR x) = ∑ x, (τ * (-(U x - r * d x)) * (l x + LH x) +
      τ * r * (-d x) * (l x + LR x) + τ * (-(U x - r * d x) * (LR x - LH x))) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring
end GlobalTheory.CovHt.Link.FrameLog
