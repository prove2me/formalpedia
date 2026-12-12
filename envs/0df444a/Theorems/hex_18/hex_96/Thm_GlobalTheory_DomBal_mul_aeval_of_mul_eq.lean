-- Prove2me | Theorems.hex_18.hex_96.Thm_GlobalTheory_DomBal_mul_aeval_of_mul_eq
-- name    : GlobalTheory.DomBal.mul_aeval_of_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:18:26.655686+00:00
-- url     : https://prove2.me/theorems/1896687a-a77b-5e0c-ab4c-4b1027a87e16
-- title:
--   Dom Bal: mul aeval of mul eq
-- statement:
--   The Dom Bal construction uses the mul aeval of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L138-L147

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal

theorem GlobalTheory.DomBal.mul_aeval_of_mul_eq {n : ℕ} {A T T' : Matrix (Fin n) (Fin n) ℝ} (h : A * T = T' * A) (p : ℝ[X]) :
    A * aeval T p = aeval T' p * A := by sorry
