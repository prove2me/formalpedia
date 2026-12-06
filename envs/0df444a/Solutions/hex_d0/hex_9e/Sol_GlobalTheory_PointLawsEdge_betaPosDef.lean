-- Prove2me | solution 1 for GlobalTheory.PointLawsEdge.betaPosDef
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:35.371375+00:00
-- url     : https://prove2.me/submissions/a3da6c6e-d03e-4945-bfe2-20da15b28b24

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodFormAdditiveBalancedPosDefBoundedRank
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Theorems.hex_42.hex_06.Thm_Formalism_L2_Pj_DatAt_beLin_apply
import Theorems.hex_5c.hex_1b.Thm_Formalism_L2_Pj_DatAt_beta_symm
import Theorems.hex_98.hex_ba.Thm_GlobalTheory_PointLawsEdge_betaAdd
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_PointLawsEdge_exists_lower
import Theorems.hex_89.hex_b9.Thm_GlobalTheory_PointLawsEdge_real_pos_of_int_ge
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointLawsEdge
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
theorem solution (Y : Model Xo c β) {p : ℕ} (hp : 1 < p) : BetaPosDef Y p := fun C P A => by
  obtain ⟨κ, hκ, hlow⟩ := exists_lower hp A
  let b := Module.Free.chooseBasis ℤ A.Ylat
  refine ⟨_, inferInstance, b, real_pos_of_int_ge _ (fun i k => A.beta_symm _ _) hκ fun z hz => ?_⟩
  have hne : ∑ i, z i • b i ≠ 0 := fun h => hz (funext (Fintype.linearIndependent_iff.1 b.linearIndependent z h))
  refine (hlow _ hne).trans_eq ?_
  rw [← A.beLin_apply (betaAdd Y p)]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul, DatAt.beLin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
