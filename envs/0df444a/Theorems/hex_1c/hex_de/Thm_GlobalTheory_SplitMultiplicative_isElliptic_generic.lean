-- Prove2me | Theorems.hex_1c.hex_de.Thm_GlobalTheory_SplitMultiplicative_isElliptic_generic
-- name    : GlobalTheory.SplitMultiplicative.isElliptic_generic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:06:48.411487+00:00
-- url     : https://prove2.me/theorems/1cdef472-52d8-5dbd-928d-601ca86675e1
-- title:
--   Split Multiplicative: is Elliptic generic
-- statement:
--   The Split Multiplicative construction uses the is Elliptic generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSemiAbelianAndSpecialFibre.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSemiAbelianAndSpecialFibre.lean#L26-L34

import Mathlib
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationUnconditiona
import Definitions.hex_1f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianAndSpecialFibre
import Theorems.hex_e2.hex_44.Thm_GlobalTheory_MultiplicativeReduction_isElliptic_generic
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SplitMultiplicative
open IsLocalRing
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.WeierstrassCurve GlobalTheory.MultiplicativeReduction
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem GlobalTheory.SplitMultiplicative.isElliptic_generic {a : V} (ha : a ∈ maximalIdeal V) (ha0 : a ≠ 0) :
    ((⟨1, 0, 0, a, 0⟩ : WeierstrassCurve V).map (algebraMap _ (FractionRing V))).IsElliptic := by sorry
