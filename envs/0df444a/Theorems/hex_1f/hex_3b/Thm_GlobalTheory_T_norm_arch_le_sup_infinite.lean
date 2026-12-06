-- Prove2me | Theorems.hex_1f.hex_3b.Thm_GlobalTheory_T_norm_arch_le_sup_infinite
-- name    : GlobalTheory.T.norm_arch_le_sup_infinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:47.949623+00:00
-- url     : https://prove2.me/theorems/1f3bdb3b-b775-59bf-b598-d6e659783110
-- title:
--   T: norm arch le sup infinite
-- statement:
--   The T construction uses the norm arch le sup infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormArchLeSupInfiniteStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormArchLeSupInfiniteStatement.lean#L13-L15

import Mathlib
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_8f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_arch_le_sup_infinite : ∀ (F : Type) [Field F] [NumberField F] (a : AF F),
    (∀ w, ‖archAt F w a‖ ≤ ‖evI F a‖) ∧ ∀ B : ℝ, 0 ≤ B → (∀ w, ‖archAt F w a‖ ≤ B) → ‖evI F a‖ ≤ B := by sorry
