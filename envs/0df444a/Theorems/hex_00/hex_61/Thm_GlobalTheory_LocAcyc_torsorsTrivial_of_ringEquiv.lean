-- Prove2me | Theorems.hex_00.hex_61.Thm_GlobalTheory_LocAcyc_torsorsTrivial_of_ringEquiv
-- name    : GlobalTheory.LocAcyc.torsorsTrivial_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:15.585775+00:00
-- url     : https://prove2.me/theorems/006171ad-4562-5c4e-bdfb-f6191ca44453
-- title:
--   Loc Acyc: torsors Trivial of ring Equiv
-- statement:
--   The Loc Acyc construction uses the torsors Trivial of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialGenericFibreOfStrictHenselClosedFib.lean#L8-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialGenericFibreOfStrictHenselClosedFib.lean#L8-L66

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialGenericFibreOfStrictHenselClosedFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.torsorsTrivial_of_ringEquiv {B B' : Type} [CommRing B] [CommRing B'] (e : B ≃+* B')
    (q : ℕ) (h : TorsorsTrivial B' q) : TorsorsTrivial B q := by sorry
