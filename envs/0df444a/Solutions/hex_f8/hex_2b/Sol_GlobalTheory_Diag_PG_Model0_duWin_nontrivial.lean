-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model0.duWin_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:02.405452+00:00
-- url     : https://prove2.me/submissions/7c0da9c6-0de3-4fc2-870b-ef4700e71fb2

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Theorems.hex_ba.hex_86.Thm_GlobalTheory_Diag_PG_Model0_duWin_forces
import Theorems.hex_72.hex_cd.Thm_GlobalTheory_Diag_PG_Model0_duWin_three
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_Diag_PG_Model0_recd_duS
import Theorems.hex_4d.hex_a1.Thm_GlobalTheory_Diag_PG_Model0_succ_pred_pow
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_e9.hex_36.Thm_P2M_Formalism_BasicNotions_Examples__examplePrime_prime_980fabbe9c67


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions.Examples₂
namespace GlobalTheory.Diag.PG.Model0
theorem _root_.solution : (∃ D : D7, DuWin D 3 ∧ ∀ u, D.duS u ≠ 0) ∧ ∃ D : D7, ¬ DuWin D 3 ∧ ∀ u, D.duS u ≠ 0 := by
  obtain ⟨N, hN⟩ := succ_pred_pow T0 R0.k R0.f examplePrime_prime.two_le (by decide)
  have h : DuWin (recd N) 3 := duWin_three _ fun u => by rw [recd_duS]; exact hN
  refine ⟨⟨_, h, (duWin_forces h (by norm_num)).2⟩, recd (9 * N + 9), fun h' => ?_, fun u => by
    rw [recd_duS]; omega⟩
  have a := (h ()).1
  have b := (h' ()).2
  rw [recd_duS N ()] at a
  rw [recd_duS (9 * N + 9) ()] at b
  have e : ((recd (9 * N + 9)).mem ()).A.GamP ^ (-2 : ℤ) * (recd (9 * N + 9)).what₂.Dstar =
      ((recd N).mem ()).A.GamP ^ (-2 : ℤ) * (recd N).what₂.Dstar := rfl
  rw [e] at b
  push_cast at a b
  linarith
end GlobalTheory.Diag.PG.Model0
