-- Prove2me | Theorems.hex_3f.hex_fc.Thm_GlobalTheory_T_conjFixed_integral_isUnit_or_idem_sub_unit
-- name    : GlobalTheory.T.conjFixed_integral_isUnit_or_idem_sub_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:04:52.305142+00:00
-- url     : https://prove2.me/theorems/3ffcd178-927b-5cbd-87c3-92e8981dfe49
-- title:
--   T: conj Fixed integral is Unit or idem sub unit
-- statement:
--   The T construction uses the conj Fixed integral is Unit or idem sub unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjFixedIntegralIsUnitOrIdemSubUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjFixedIntegralIsUnitOrIdemSubUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjFixedIntegralIsUnitOrIdemSubUnit
import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjFixedIntegralIsUnitOrIdemSubUnitStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjFixed_integral_isUnit_or_idem_sub_unit : ∀ (D : D7) (v : Pl D) (ε : AE D), Tame D v → ε * ε = ε → cA D ε = ε → ε ∈ intAt D (· = v) → (∀ a, a ∈ idAt D (· = v) ↔ ε * a = a) → ∀ x ∈ intAt D (· = v), cA D x = x → (∃ y ∈ intAt D (· = v), x * y = ε) ∨ (∃ y ∈ intAt D (· = v), (ε - x) * y = ε) := by sorry
