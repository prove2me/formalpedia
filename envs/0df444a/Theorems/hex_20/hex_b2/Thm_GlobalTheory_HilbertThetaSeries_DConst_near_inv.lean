-- Prove2me | Theorems.hex_20.hex_b2.Thm_GlobalTheory_HilbertThetaSeries_DConst_near_inv
-- name    : GlobalTheory.HilbertThetaSeries.DConst.near_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:36:09.44761+00:00
-- url     : https://prove2.me/theorems/20b2cc68-17a2-5838-950d-21caaa53835c
-- title:
--   DConst: near inv
-- statement:
--   The DConst construction uses the near inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/WeilIndexConstantCongruentOneModPrime.lean#L163-L172

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Theorems.hex_3e.hex_f5.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_near_inv
import Theorems.hex_c9.hex_9b.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_near_inv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_35.hex_d4.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_SIdemPf_near_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DConst
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.DConst.near_inv {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖x⁻¹ - 1‖ ≤ (p : ℝ)⁻¹ := by sorry
