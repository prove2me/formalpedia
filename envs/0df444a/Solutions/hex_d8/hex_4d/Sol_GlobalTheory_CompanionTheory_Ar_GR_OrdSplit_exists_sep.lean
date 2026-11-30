-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:36.120549+00:00
-- url     : https://prove2.me/submissions/7caeff30-c2fe-4a45-a636-5440b6475e2a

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
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
theorem _root_.solution {v : Valuation C NNReal} (hv : v.Integers R) (AA : HopfOrder (C := C) R N)
    {y : N} (hy : y ∉ nearZero v AA) : ∃ h ∈ AA.carrier, h y = 0 ∧ v (h 0) = 1 := by
  have hy' : ∃ g ∈ AA.carrier, ¬ v (g y - g 0) < 1 := by
    by_contra hcon
    push_neg at hcon
    exact hy fun g hg => hcon g hg
  obtain ⟨g, hg, hn⟩ := hy'
  obtain ⟨r, hr⟩ := AA.le_int hg y
  obtain ⟨s, hs⟩ := AA.le_int hg 0
  refine ⟨g - r • 1, AA.carrier.sub_mem hg (AA.carrier.smul_mem r AA.one_mem), ?_, ?_⟩
  · simp [Algebra.smul_def, hr]
  · have h1 : v (g y - g 0) ≤ 1 := by
      rw [← hr, ← hs, ← map_sub]
      exact hv.map_le_one _
    have h2 : v (g y - g 0) = 1 := le_antisymm h1 (not_lt.1 hn)
    have h3 : (g - r • (1 : N → C)) 0 = -(g y - g 0) := by
      simp [Algebra.smul_def, hr]
    rw [h3, Valuation.map_neg, h2]
end GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
