-- Prove2me | Theorems.hex_09.hex_37.Thm_GlobalTheory_RealLift_SteepHarm_fockAct2_Eab_apply
-- name    : GlobalTheory.RealLift.SteepHarm.fockAct2_Eab_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:40:16.751893+00:00
-- url     : https://prove2.me/theorems/093730d5-fdb5-5029-91db-c53db6b2cf4f
-- title:
--   Steep Harm: fock Act2 Eab apply
-- statement:
--   The Steep Harm construction uses the fock Act2 Eab apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L34-L40

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.RealLift.SteepHarm.fockAct2_Eab_apply {P Q R S : ℕ} (c d : Ix R S) (g : Pol P Q R S) :
    fockAct2 P Q R S (Eab c d) g = ∑ a : Ix P Q, (raiB (a, c) (lowB (a, d) g) +
      if c = d then (1 / 2 : ℂ) • g else 0) := by sorry
