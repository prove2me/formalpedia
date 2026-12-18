-- Prove2me | Theorems.hex_12.hex_c9.Thm_GlobalTheory_Poinc_Sep_defOver_spMap
-- name    : GlobalTheory.Poinc.Sep.defOver_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:40:53.354717+00:00
-- url     : https://prove2.me/theorems/12c94cac-58c2-5f6d-8f6d-b3e05ba5dd92
-- title:
--   Sep: def Over sp Map
-- statement:
--   The Sep construction uses the def Over sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValMemOfCorrPull.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValMemOfCorrPull.lean#L75-L76

import Mathlib
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_b1.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpTorsionDefOver
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep
variable {K : Type} [Field K] (k₀ : Subfield K)

theorem GlobalTheory.Poinc.Sep.defOver_spMap {R : Type} [CommRing R] (f : R →+* K) (hf : ∀ a, f a ∈ k₀) : DefOver k₀ (spMap f) := by sorry
