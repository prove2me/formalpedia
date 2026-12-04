-- Prove2me | Theorems.hex_0c.hex_c8.Thm_GlobalTheory_RealLift_SteepHarm_sum_fin_ite_lt
-- name    : GlobalTheory.RealLift.SteepHarm.sum_fin_ite_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:36:11.34185+00:00
-- url     : https://prove2.me/theorems/0cc81fd7-6aca-5f64-b34d-c1059c775325
-- title:
--   Steep Harm: sum fin ite lt
-- statement:
--   The Steep Harm construction uses the sum fin ite lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L187-L192

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm

theorem GlobalTheory.RealLift.SteepHarm.sum_fin_ite_lt (P R : ℕ) (hPR : P ≤ R) (a b : ℚ) :
    ∑ k : Fin R, (if (k : ℕ) < P then a else b) = P * a + ((R - P : ℕ) : ℚ) * b := by sorry
