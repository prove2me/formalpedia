-- Prove2me | Theorems.hex_20.hex_4b.Thm_GlobalTheory_WeilM_exists_adm_eq_thetaSum_of_locallyCompact
-- name    : GlobalTheory.WeilM.exists_adm_eq_thetaSum_of_locallyCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:31:36.855816+00:00
-- url     : https://prove2.me/theorems/204b732e-11e9-5b95-b8a4-3171569d98e0
-- title:
--   Weil M: exists adm eq theta Sum of locally Compact
-- statement:
--   The Weil M construction uses the exists adm eq theta Sum of locally Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmissibleFormAdelicThetaSum.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmissibleFormAdelicThetaSum.lean#L95-L115

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.WeilM.exists_adm_eq_thetaSum_of_locallyCompact (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)]
    (κ : Type) [Fintype κ] : ∃ l : ((κ → AdeleRing (𝓞 F) F) → ℂ) →ₗ[ℂ] ℂ, l ∈ (adeleClass F).adm κ ∧
      ∀ Φ ∈ schA F κ, l Φ = thetaSum F Φ := by sorry
