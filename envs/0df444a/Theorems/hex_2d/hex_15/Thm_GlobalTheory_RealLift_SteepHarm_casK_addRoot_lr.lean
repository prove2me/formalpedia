-- Prove2me | Theorems.hex_2d.hex_15.Thm_GlobalTheory_RealLift_SteepHarm_casK_addRoot_lr
-- name    : GlobalTheory.RealLift.SteepHarm.casK_addRoot_lr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:16.214027+00:00
-- url     : https://prove2.me/theorems/2d158c26-3081-57cf-b72c-21d128e6cae3
-- title:
--   Steep Harm: cas K add Root lr
-- statement:
--   The Steep Harm construction uses the cas K add Root lr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L357-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L357-L368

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
open GlobalTheory.RealLift

theorem GlobalTheory.RealLift.SteepHarm.casK_addRoot_lr {R S : ℕ} (μ : Ix R S → ℚ) (i : Fin R) (j : Fin S) :
    casK (addRoot μ (.inl i) (.inr j)) = casK μ + 2 * (μ (.inl i) - μ (.inr j)) + 2 +
      ((R : ℚ) - 1 - 2 * (i : ℕ)) - ((S : ℚ) - 1 - 2 * (j : ℕ)) := by sorry
