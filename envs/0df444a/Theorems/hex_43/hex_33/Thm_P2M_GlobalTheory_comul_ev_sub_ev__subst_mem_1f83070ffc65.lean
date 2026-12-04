-- Prove2me | Theorems.hex_43.hex_33.Thm_P2M_GlobalTheory_comul_ev_sub_ev__subst_mem_1f83070ffc65
-- name    : P2M_GlobalTheory_comul_ev_sub_ev__subst_mem_1f83070ffc65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:19.711803+00:00
-- url     : https://prove2.me/theorems/43331c0f-2c8e-5df1-b7bd-5786f6d96adc
-- title:
--   P2 M Global Theory comul ev sub ev  subst mem 1f83070ffc65: P2 M Global Theory comul ev sub ev  subst mem 1f83070ffc65
-- statement:
--   The P2 M Global Theory comul ev sub ev  subst mem 1f83070ffc65 construction uses the P2 M Global Theory comul ev sub ev  subst mem 1f83070ffc65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComulChartSubSubstMemPSmul.lean#L11-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComulChartSubSubstMemPSmul.lean#L11-L53

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComulChartSubSubstMemPSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
open GlobalTheory

theorem P2M_GlobalTheory_comul_ev_sub_ev__subst_mem_1f83070ffc65 :
    ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ)
      (F : MvPowerSeries (Fin d) O), ∃ t : G.A n ⊗[O] G.A n,
        Coalgebra.comul (R := O) (c.ev n F) - c.ev₂ n (subst c.μ F) = (p : O) • t := by sorry

alias «GlobalTheory».«comul_ev_sub_ev₂_subst_mem» := P2M_GlobalTheory_comul_ev_sub_ev__subst_mem_1f83070ffc65
