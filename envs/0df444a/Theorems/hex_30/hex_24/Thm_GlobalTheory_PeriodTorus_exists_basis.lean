-- Prove2me | Theorems.hex_30.hex_24.Thm_GlobalTheory_PeriodTorus_exists_basis
-- name    : GlobalTheory.PeriodTorus.exists_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:27.56626+00:00
-- url     : https://prove2.me/theorems/30248db5-d4c3-564d-8aa4-2fb7ca02b471
-- title:
--   Period Torus: exists basis
-- statement:
--   The Period Torus construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsTorusOfPeriodHermitian.lean#L112-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsTorusOfPeriodHermitian.lean#L112-L124

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_ba.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExistsOfParts
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ConjEqNegOfSqEqNegNat
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodTorus
open Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {g : ℕ}

theorem GlobalTheory.PeriodTorus.exists_basis {A : Type} [AddCommGroup A] (P : A →+ (Fin g → ℂ)) (hd : DiscreteTopology P.range)
    (hs : Submodule.span ℝ (Set.range P) = ⊤) :
    ∃ b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), ∀ y, y ∈ Submodule.span ℤ (Set.range b) ↔ ∃ a, P a = y := by sorry
