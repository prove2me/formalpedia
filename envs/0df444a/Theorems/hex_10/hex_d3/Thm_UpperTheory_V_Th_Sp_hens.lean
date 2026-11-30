-- Prove2me | Theorems.hex_10.hex_d3.Thm_UpperTheory_V_Th_Sp_hens
-- name    : UpperTheory.V.Th.Sp.hens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:38.691156+00:00
-- url     : https://prove2.me/theorems/10d362c3-fae0-40a9-aa69-07b03c01226c
-- title:
--   Sp: hens
-- statement:
--   The Sp construction uses the hens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/HensNewton.lean#L101-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/HensNewton.lean#L101-L177

import Mathlib
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_HensNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped Ring

theorem UpperTheory.V.Th.Sp.hens :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (n : ℕ) (al : Fin n → O), Function.Injective al → ∀ K : ℕ, ∃ K' : ℕ, ∀ P : O[X], P.Monic → P.natDegree = n → (∀ k, P.coeff k - (∏ i, (X - C (al i))).coeff k ∈ maximalIdeal O ^ K') → ∃ α : Fin n → O, P = ∏ i, (X - C (α i)) ∧ ∀ i, α i - al i ∈ maximalIdeal O ^ K := by sorry
