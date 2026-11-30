-- Prove2me | Theorems.hex_46.hex_f1.Thm_GlobalTheory_IotaDet_ringHom_padicInt_eq
-- name    : GlobalTheory.IotaDet.ringHom_padicInt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:05.539127+00:00
-- url     : https://prove2.me/theorems/46f1cbcb-d18a-52ce-afc4-cde4df1a69a3
-- title:
--   Iota Det: ring Hom padic Int eq
-- statement:
--   The Iota Det construction uses the ring Hom padic Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L300-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L300-L314

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.ringHom_padicInt_eq : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (f : ℤ_[p] →+* O), f = GlobalTheory.Sandwich.padicToO p O := by sorry
