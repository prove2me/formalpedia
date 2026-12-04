-- Prove2me | Theorems.hex_43.hex_8e.Thm_GlobalTheory_GoodIdemTie_idemTie_of_tameTie
-- name    : GlobalTheory.GoodIdemTie.idemTie_of_tameTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:22.157945+00:00
-- url     : https://prove2.me/theorems/438e0244-07c9-5400-9415-36442b6d05d0
-- title:
--   Good Idem Tie: idem Tie of tame Tie
-- statement:
--   The Good Idem Tie construction uses the idem Tie of tame Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqMapDomain.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqMapDomain.lean#L12-L14

import Mathlib
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_15.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.GoodIdemTie
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime

theorem GlobalTheory.GoodIdemTie.idemTie_of_tameTie (hG : GlobalTheory.Published.GreenCuspidal) (D : D7) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
    (hT : GlobalTheory.DimPartsCompare.TameTie D om) : GlobalTheory.DimPartsCompare.IdemTie D om := by sorry
