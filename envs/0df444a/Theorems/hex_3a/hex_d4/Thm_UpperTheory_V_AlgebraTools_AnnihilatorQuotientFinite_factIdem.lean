-- Prove2me | Theorems.hex_3a.hex_d4.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_factIdem
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.factIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:12:40.552086+00:00
-- url     : https://prove2.me/theorems/3ad4fae3-4f90-5787-abdf-9a12157f5809
-- title:
--   Annihilator Quotient Finite: fact Idem
-- statement:
--   The Annihilator Quotient Finite construction uses the fact Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L6-L35

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.factIdem :
    ∀ {G : Type*} [Monoid G] [Finite G] (a : G), ∃ N : ℕ, IsIdempotentElem (a ^ N.factorial) ∧ ∀ j, N ≤ j → a ^ j.factorial = a ^ N.factorial := by sorry
