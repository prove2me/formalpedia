-- Prove2me | Theorems.hex_0e.hex_c8.Thm_GlobalTheory_ThetaDecay_dH_smul
-- name    : GlobalTheory.ThetaDecay.dH_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:06:53.23047+00:00
-- url     : https://prove2.me/theorems/0ec8e836-b2f8-5e96-9b44-21d8fd0e44bd
-- title:
--   Theta Decay: d H smul
-- statement:
--   The Theta Decay construction uses the d H smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DHRealAdSmul.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DHRealAdSmul.lean#L33-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_Mem_Lift_dH_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaDecay.dH_smul (ψ : AddChar (AF F) ℂ) (w : (κ → AF F) × (κ → AF F)) (a : ℂ) (Φ : (κ → AF F) → ℂ) :
    dH ψ w (a • Φ) = a • dH ψ w Φ := by sorry
