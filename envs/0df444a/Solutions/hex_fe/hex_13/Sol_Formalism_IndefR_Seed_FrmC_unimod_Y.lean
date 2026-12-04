-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.unimod_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:23:18.018256+00:00
-- url     : https://prove2.me/submissions/fb75e9c3-43f3-4392-a040-95b9267560b2

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_b9.hex_b4.Thm_Formalism_IndefR_Seed_FrmC_frMat_unimod
import Theorems.hex_b3.hex_c0.Thm_Formalism_IndefR_Seed_FrmC_intAt_of_isIntegral
import Theorems.hex_b4.hex_a8.Thm_Formalism_IndefR_Seed_FrmC_intAt_inv_nat
import Theorems.hex_5c.hex_79.Thm_Formalism_IndefR_Seed_FrmC_intAt_nat
import Theorems.hex_e4.hex_81.Thm_Formalism_IndefR_Seed_FrmC_intAt_mul
import Theorems.hex_0d.hex_a1.Thm_Formalism_IndefR_Seed_FrmC_intAt_neg
import Theorems.hex_df.hex_55.Thm_Formalism_IndefR_Seed_FrmC_intAt_one
import Theorems.hex_73.hex_57.Thm_Formalism_IndefR_Seed_FrmC_rank_Yc
import Theorems.hex_0e.hex_4b.Thm_Formalism_IndefR_Seed_FrmC_k_le_N
import Theorems.hex_8c.hex_48.Thm_Formalism_IndefR_Seed_FrmC_pz_ne
import Theorems.hex_8d.hex_08.Thm_Formalism_IndefR_Seed_FrmC_scJ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution {D : D7} {pz lam : D.host.E} (hF : DiagonalEntries D pz lam) (j : ℕ) (hj : j < D.R.m) (PP : Pl D.host.E)
    (hT : ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) :
    UnimodAt PP (frMat (Yc D j).rank D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scJ D j) pz) := by
  have hTi := intAt_inv_nat PP _ hT
  have hpzU : pz⁻¹ = star pz * ((D.sp.T : ℕ) : D.host.E)⁻¹ := by
    rw [← hF.hpz]
    field_simp [pz_ne hF]
  refine frMat_unimod _ _ _ _ _ _ _ _ PP (rank_Yc hF j hj) (k_le_N D j) hF.hlam (scJ_ne D j) (pz_ne hF)
    (intAt_of_isIntegral PP hF.lamI) (intAt_of_isIntegral PP hF.lamcI) (intAt_of_isIntegral PP hF.pzI)
    (by rw [hpzU]; exact intAt_mul PP (intAt_of_isIntegral PP hF.pzcI) hTi) (fun i => ?_) (fun i => ?_)
  · unfold scJ; split_ifs
    · exact intAt_neg PP (intAt_nat PP _)
    · exact intAt_one PP
  · unfold scJ; split_ifs
    · rw [inv_neg]; exact intAt_neg PP hTi
    · rw [inv_one]; exact intAt_one PP
end Formalism.IndefR.Seed.FrmC
