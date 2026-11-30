-- Prove2me | Theorems.hex_40.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isHomogeneous_of_isMultiHomogIdeal
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.isHomogeneous_of_isMultiHomogIdeal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:10:00.36582+00:00
-- url     : https://prove2.me/theorems/403c0aa6-6ad7-4a02-b9e3-91f0c444579d
-- title:
--   Geo: is Homogeneous of is Multi Homog Ideal
-- statement:
--   The Geo construction uses the is Homogeneous of is Multi Homog Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterDivSupp.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterDivSupp.lean#L69-L76

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppA
import Definitions.hex_7a.hex_ce.Def_Lemmata_GeneralBFactTerForm_Imports
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem ReciprocityTheory.ChartRestriction.G.Geo.isHomogeneous_of_isMultiHomogIdeal [DecidableEq K] {P : Ideal (MRing ι)}
    (h : IsMultiHomogIdeal P) (k : K) :
    P.IsHomogeneous (weightedHomogeneousSubmodule ℤ (blockWeight (ι := ι) k)) := by sorry
