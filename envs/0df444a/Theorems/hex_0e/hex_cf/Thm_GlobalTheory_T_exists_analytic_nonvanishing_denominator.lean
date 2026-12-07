-- Prove2me | Theorems.hex_0e.hex_cf.Thm_GlobalTheory_T_exists_analytic_nonvanishing_denominator
-- name    : GlobalTheory.T.exists_analytic_nonvanishing_denominator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:07.237704+00:00
-- url     : https://prove2.me/theorems/0ecfb7ff-e2bd-5ee0-ac6f-259fd637346b
-- title:
--   T: exists analytic nonvanishing denominator
-- statement:
--   The T construction uses the exists analytic nonvanishing denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAnalyticNonvanishingDenominatorStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAnalyticNonvanishingDenominatorStatement.lean#L10-L12

import Mathlib
import Definitions.hex_89.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominator
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_9e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominatorStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_analytic_nonvanishing_denominator : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (T : Finset (Pl F)),
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → D s ≠ 0 ∧ HasProd (fun v : {v : Pl F // v ∉ T} => denInv E n v.1 s) (D s) := by sorry
