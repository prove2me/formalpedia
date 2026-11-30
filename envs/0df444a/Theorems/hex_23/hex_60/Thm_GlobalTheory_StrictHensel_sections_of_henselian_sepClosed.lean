-- Prove2me | Theorems.hex_23.hex_60.Thm_GlobalTheory_StrictHensel_sections_of_henselian_sepClosed
-- name    : GlobalTheory.StrictHensel.sections_of_henselian_sepClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:03.465963+00:00
-- url     : https://prove2.me/theorems/23605780-99d1-5bb0-b781-1b222fa2c4c4
-- title:
--   Strict Hensel: sections of henselian sep Closed
-- statement:
--   The Strict Hensel construction uses the sections of henselian sep Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L78-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictlyHenselianIff.lean#L78-L108

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.StrictHensel

theorem GlobalTheory.StrictHensel.sections_of_henselian_sepClosed {R : Type} [CommRing R] [IsLocalRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime]
    (hq : q.comap (algebraMap R A) = maximalIdeal R) :
    ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q := by sorry
