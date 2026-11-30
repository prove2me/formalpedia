-- Prove2me | Theorems.hex_02.hex_4a.Thm_Formalism_ExponentWindows_pow_dvd_of_mul_C_mem
-- name    : Formalism.ExponentWindows.pow_dvd_of_mul_C_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:32:35.653054+00:00
-- url     : https://prove2.me/theorems/024ad33a-7fb0-568d-b4ea-829a79250cc8
-- title:
--   Exponent Windows: pow dvd of mul C mem
-- statement:
--   The Exponent Windows construction uses the pow dvd of mul C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L188-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L188-L214

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ExponentWindows.pow_dvd_of_mul_C_mem (ϖ : O) (hϖ : Irreducible ϖ) (P₀ P₁ : PowerSeries O)
    (hs : IsSat ϖ P₀) (c K : ℕ) (δ : O)
    (hnot : P₁ ∉ Ideal.span {C (ϖ ^ (c + 1)), P₀})
    (hmem : P₁ * C δ ∈ Ideal.span {C (ϖ ^ K), P₀}) : ϖ ^ K ∣ ϖ ^ c * δ := by sorry
