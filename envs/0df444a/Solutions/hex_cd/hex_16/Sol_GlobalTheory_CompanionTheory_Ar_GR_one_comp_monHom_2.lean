-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.GR.one_comp_monHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:41.969273+00:00
-- url     : https://prove2.me/submissions/3414aeba-11c3-483d-9652-16ead56b054e

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_b3.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsFiniteFlatSubgroupStatement
import Definitions.hex_05.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsIsogenyHopfOrderStatement
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHomomorphismCompatibleStatement
import Definitions.hex_ea.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHopfOrderStatement
import Definitions.hex_9f.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderPullbackAlongHomStatement
import Definitions.hex_6c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenerationAlongInvariantsStatement
import Definitions.hex_7b.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbelianSchemeTorsionAugmentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
theorem solution {S : Scheme.{0}} {T G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    [IsMonHom f] : (1 : T ⟶ G) ≫ f = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
