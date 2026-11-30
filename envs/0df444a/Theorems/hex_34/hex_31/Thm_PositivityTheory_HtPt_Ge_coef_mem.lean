-- Prove2me | Theorems.hex_34.hex_31.Thm_PositivityTheory_HtPt_Ge_coef_mem
-- name    : PositivityTheory.HtPt.Ge.coef_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:47.199291+00:00
-- url     : https://prove2.me/theorems/3431b488-826f-4d4c-a474-e568b76da501
-- title:
--   Ge: coef mem
-- statement:
--   The Ge construction uses the coef mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoefMemDual.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoefMemDual.lean#L71-L82

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_c4.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeFrame
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_7f.hex_b5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinitelyGeneratedHomology
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {B : Subalgebra o Ω} {u : Ω} {hu : u ∈ B}
variable {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.HtPt.Ge.coef_mem [IsFractionRing B Ω] {P : Type} [AddCommGroup P] [Module B P] (ι : P →ₗ[B] V)
    (hι : Function.Injective ι) {k : ℕ} (b : Basis (Fin k) B P) (T : Fin k → Ω) (n : ℕ) (x : P)
    (e : u ^ n • ∑ a, T a • ι (b a) = ι x) (a : Fin k) : T a ∈ loc B u hu := by sorry
