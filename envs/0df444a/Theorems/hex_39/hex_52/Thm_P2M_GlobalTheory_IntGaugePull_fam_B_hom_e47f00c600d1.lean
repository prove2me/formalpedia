-- Prove2me | Theorems.hex_39.hex_52.Thm_P2M_GlobalTheory_IntGaugePull_fam_B_hom_e47f00c600d1
-- name    : P2M_GlobalTheory_IntGaugePull_fam_B_hom_e47f00c600d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:39:34.600669+00:00
-- url     : https://prove2.me/theorems/3952c373-ee96-543b-93fb-d7e0c1478f4e
-- title:
--   P2 M Global Theory Int Gauge Pull fam B hom e47f00c600d1: P2 M Global Theory Int Gauge Pull fam B hom e47f00c600d1
-- statement:
--   The P2 M Global Theory Int Gauge Pull fam B hom e47f00c600d1 construction uses the P2 M Global Theory Int Gauge Pull fam B hom e47f00c600d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackSectionIntegralValueDualPoint.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackSectionIntegralValueDualPoint.lean#L83-L87

import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrVal
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_54.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackSectionIntegralValueDualPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IntGaugePull

theorem P2M_GlobalTheory_IntGaugePull_fam_B_hom_e47f00c600d1 {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (β : D.X) (i : Fin 4) :
    D.famφB β i ≫ D.P.A.hom = D.P.A.hom := by sorry

alias «GlobalTheory».«IntGaugePull».«famφB_hom» := P2M_GlobalTheory_IntGaugePull_fam_B_hom_e47f00c600d1
