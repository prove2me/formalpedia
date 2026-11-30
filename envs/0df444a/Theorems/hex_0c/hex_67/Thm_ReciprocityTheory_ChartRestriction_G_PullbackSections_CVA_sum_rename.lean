-- Prove2me | Theorems.hex_0c.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_sum_rename
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.sum_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:52.900938+00:00
-- url     : https://prove2.me/theorems/0c67bc77-a46b-5194-81ea-aa27a410162c
-- title:
--   CVA: sum rename
-- statement:
--   The CVA construction uses the sum rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L106-L115

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
open MvPolynomial
variable {T : Type} {r : T → ℕ} {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.sum_rename {k : Type} [CommRing k] (P : MvPolynomial (Letter T r n) k)
    (G : ((Σ σ : T, Fin (r σ)) × Fin n →₀ ℕ) → k) :
    ∑ mo ∈ (rename (lEq (T := T) (r := r) (n := n)) P).support, (rename lEq P).coeff mo * G mo =
      ∑ mo ∈ P.support, P.coeff mo * G (Finsupp.mapDomain lEq mo) := by sorry
