-- Prove2me | Theorems.hex_0f.hex_18.Thm_GlobalTheory_ThetaOppParab_thetaSum_negOp
-- name    : GlobalTheory.ThetaOppParab.thetaSum_negOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:20:42.436863+00:00
-- url     : https://prove2.me/theorems/0f18cc26-9f6d-587c-a2bc-c972c01e7264
-- title:
--   Theta Opp Parab: theta Sum neg Op
-- statement:
--   The Theta Opp Parab construction uses the theta Sum neg Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L97-L104

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_a3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizerStatement
import Definitions.hex_e3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumDoubledWeilAntidiagonalInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaOppParab
variable {κ : Type}
variable (F : Type) [Field F] [NumberField F]
open scoped Classical

theorem GlobalTheory.ThetaOppParab.thetaSum_negOp [Fintype κ] (φ : (κ ⊕ κ → AF F) → ℂ) : thetaSum F (negOp F φ) = thetaSum F φ := by sorry
