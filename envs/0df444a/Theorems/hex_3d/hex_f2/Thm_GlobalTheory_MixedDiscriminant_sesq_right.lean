-- Prove2me | Theorems.hex_3d.hex_f2.Thm_GlobalTheory_MixedDiscriminant_sesq_right
-- name    : GlobalTheory.MixedDiscriminant.sesq_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:21.147582+00:00
-- url     : https://prove2.me/theorems/3df2a161-7fcf-5e17-a575-235b71604659
-- title:
--   Mixed Discriminant: sesq right
-- statement:
--   The Mixed Discriminant construction uses the sesq right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L41-L49

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}

theorem GlobalTheory.MixedDiscriminant.sesq_right {F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hF : IsSesq F) (v w : Fin n → ℂ) :
    F v w = ∑ a, conj (w a) * F v (Pi.single a 1) := by sorry
