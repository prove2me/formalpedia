-- Prove2me | Theorems.hex_34.hex_19.Thm_GlobalTheory_ExpTie_Lift_thick_of_mem
-- name    : GlobalTheory.ExpTie.Lift.thick_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:51:47.326679+00:00
-- url     : https://prove2.me/theorems/3419febe-1595-5151-bd69-24b1b6dfb77e
-- title:
--   Lift: thick of mem
-- statement:
--   The Lift construction uses the thick of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoThickPlaceCentreWindow.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoThickPlaceCentreWindow.lean#L13-L34

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_ae.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoThickPlaceCentreWindow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
variable {D : D7}

theorem GlobalTheory.ExpTie.Lift.thick_of_mem (L : Formalism.BasicNotions.SizeData₂ D) (j : Fin D.R.m) (τ : D.what₂.Tau) (hv : ValsAt L j τ)
    (hτ : τ ∈ (wts L j).T2) :
    (parOf L j).Thick ((wts L j).e τ) ∧ ((wts L j).xp τ : ℝ) ≤ (parOf L j).h := by sorry
