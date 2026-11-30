-- Prove2me | Theorems.hex_41.hex_eb.Thm_GlobalTheory_Pat_dvr_of_maximalIdeal_eq_span
-- name    : GlobalTheory.Pat.dvr_of_maximalIdeal_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:54.511866+00:00
-- url     : https://prove2.me/theorems/41ebab1f-0114-4aff-ba45-9a9fcc32b311
-- title:
--   Pat: dvr of maximal Ideal eq span
-- statement:
--   The Pat construction uses the dvr of maximal Ideal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulPowOfMaximalIdealEqSpan.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulPowOfMaximalIdealEqSpan.lean#L19-L43

import Mathlib
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ProjectionSurjective
import Definitions.hex_37.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqPowMulUnit
import Definitions.hex_5c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulPowOfMaximalIdealEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Pat
open GlobalTheory GlobalTheory.Pat

theorem GlobalTheory.Pat.dvr_of_maximalIdeal_eq_span {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {π : S} (hm : maximalIdeal S = Ideal.span {π}) (hreg : ∀ a : S, π * a = 0 → a = 0) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible π := by sorry
