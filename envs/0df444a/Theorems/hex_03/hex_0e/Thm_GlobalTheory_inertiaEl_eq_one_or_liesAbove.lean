-- Prove2me | Theorems.hex_03.hex_0e.Thm_GlobalTheory_inertiaEl_eq_one_or_liesAbove
-- name    : GlobalTheory.inertiaEl_eq_one_or_liesAbove
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:09:27.087918+00:00
-- url     : https://prove2.me/theorems/030eebad-8220-48fd-90b2-13c08ffb70b4
-- title:
--   Global Theory: inertia El eq one or lies Above
-- statement:
--   The Global Theory construction uses the inertia El eq one or lies Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertiaElementEqOneOrLiesAboveFinitePlace.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertiaElementEqOneOrLiesAboveFinitePlace.lean#L8-L51

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_14.hex_6b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGBasic
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.HilbertClassField
open GlobalTheory

theorem GlobalTheory.inertiaEl_eq_one_or_liesAbove : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω),
    ReciprocityTheory.ChartRestriction.L1.InertiaEl A g → g = 1 ∨ ∃ v : HeightOneSpectrum (𝓞 E), LiesAbove A v := by sorry
