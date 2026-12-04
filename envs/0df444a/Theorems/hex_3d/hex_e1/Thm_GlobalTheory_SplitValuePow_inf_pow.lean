-- Prove2me | Theorems.hex_3d.hex_e1.Thm_GlobalTheory_SplitValuePow_inf_pow
-- name    : GlobalTheory.SplitValuePow.inf_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:19.328303+00:00
-- url     : https://prove2.me/theorems/3de1e150-715f-539c-a8f1-032bfadbe2b7
-- title:
--   Split Value Pow: inf pow
-- statement:
--   The Split Value Pow construction uses the inf pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotIsOfFinOrderHeckeCharacterValueCompletelySpli.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotIsOfFinOrderHeckeCharacterValueCompletelySpli.lean#L15-L18

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhereStatement
import Definitions.hex_5b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
import Definitions.hex_49.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsOfFinOrderHeckeCharacterValueCompletelySpli
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.SplitValuePow

theorem GlobalTheory.SplitValuePow.inf_pow {L : Type} [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) (N : ℕ) (k : Lˣ) :
    (χ ^ N).inf k = χ.inf k ^ N := by sorry
