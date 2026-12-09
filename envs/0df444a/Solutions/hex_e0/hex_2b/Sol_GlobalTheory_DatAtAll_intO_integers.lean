-- Prove2me | solution 1 for GlobalTheory.DatAtAll.intO_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:24.799466+00:00
-- url     : https://prove2.me/submissions/57ad1aa2-1425-4d98-927e-3059b7a5f267

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_85.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralClosureFiniteLocalCompleteMixedChar
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsNoetherianRingOfIsAdicComplete
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_d5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDataNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open IsLocalRing Polynomial
open scoped CategoryTheory.Obj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.DatAtAll
namespace GlobalTheory.DatAtAll
theorem _root_.solution (C : Type) [NormedField C] [IsUltrametricDist C] :
    (NormedField.valuation (K := C)).Integers (intO C) where
  hom_inj := Subtype.val_injective
  map_le_one x := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe]
    exact x.2
  exists_of_le_one r hr := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe] at hr
    exact ⟨⟨r, hr⟩, rfl⟩
end GlobalTheory.DatAtAll
