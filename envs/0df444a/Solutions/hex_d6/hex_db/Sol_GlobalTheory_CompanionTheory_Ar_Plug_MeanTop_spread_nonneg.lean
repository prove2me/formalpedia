-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.MeanTop.spread_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:35.098838+00:00
-- url     : https://prove2.me/submissions/25fd112b-2c45-4fa2-9e61-2c2c7f6b3f06

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_75.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CostTwoLogBoundStatement
import Definitions.hex_95.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBoundStatement
import Definitions.hex_37.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGoodLevelStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_c6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianCmCompLawsBound
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_00.hex_00.Thm_GlobalTheory_PushInv_spread
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_TorsionGen_spread
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.MeanTop
namespace GlobalTheory.CompanionTheory.Ar.Plug.MeanTop
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} (hN : 0 < N) (u : Top.Wt Ψ N) : 0 ≤ Top.spread u := by
  unfold Top.spread
  refine Finset.sum_nonneg fun τ _ => ?_
  have i0 : Fin N := ⟨0, hN⟩
  have h1 := ciInf_le (Set.finite_range (fun i => u τ i)).bddBelow i0
  have h2 := le_ciSup (Set.finite_range (fun i => u τ i)).bddAbove i0
  linarith
end GlobalTheory.CompanionTheory.Ar.Plug.MeanTop
