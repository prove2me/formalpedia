-- Prove2me | Theorems.hex_45.hex_a4.Thm_GlobalTheory_ConjRegroup_mk_eq_iff
-- name    : GlobalTheory.ConjRegroup.mk_eq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:34.27311+00:00
-- url     : https://prove2.me/theorems/45a4042f-3dae-5403-9c82-8c61bc5bbc1c
-- title:
--   Conj Regroup: mk eq iff
-- statement:
--   The Conj Regroup construction uses the mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L33-L41

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.ConjRegroup

theorem GlobalTheory.ConjRegroup.mk_eq_iff {H : Type} [Group H] (x y : H) :
    (Quot.mk _ x : TwCl (MonoidHom.id H)) = Quot.mk _ y ↔ ∃ g, y = g⁻¹ * x * g := by sorry
