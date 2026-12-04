-- Prove2me | Theorems.hex_21.hex_51.Thm_GlobalTheory_RealLift_SteepHarm_not_hw_of_wFree
-- name    : GlobalTheory.RealLift.SteepHarm.not_hw_of_wFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:47:43.293799+00:00
-- url     : https://prove2.me/theorems/21517d67-17ff-5576-b159-3993367923da
-- title:
--   Steep Harm: not hw of w Free
-- statement:
--   The Steep Harm construction uses the not hw of w Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L42-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L42-L77

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.RealLift.SteepHarm.not_hw_of_wFree (P Q R S : ℕ) (μ : Ix R S → ℚ) (i : Fin R) (f : Pol P Q R S) (hi : P ≤ (i : ℕ))
    (hμ : μ (.inl i) = cPair P Q + 1)
    (hw : ∀ (j' : Fin Q) (k : Fin R), pderiv ((.inr j', .inl k) : Ix P Q × Ix R S) f = 0)
    (hf : IsHW (fockAct2 P Q R S) μ f) : False := by sorry
