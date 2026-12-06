-- Prove2me | Theorems.hex_12.hex_89.Thm_GlobalTheory_DivAbsBig_exists_idele_absE_gt_one
-- name    : GlobalTheory.DivAbsBig.exists_idele_absE_gt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:58:57.719472+00:00
-- url     : https://prove2.me/theorems/1289f63a-6e78-5c5e-8ae5-2e64a2e7752a
-- title:
--   Div Abs Big: exists idele abs E gt one
-- statement:
--   The Div Abs Big construction uses the exists idele abs E gt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdeleAbsGtOne.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdeleAbsGtOne.lean#L13-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOne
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DivAbsBig

theorem GlobalTheory.DivAbsBig.exists_idele_absE_gt_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∃ t : (AE F E)ˣ, 1 < (absE F E t : ℝ) := by sorry
