-- Prove2me | solution 1 for GlobalTheory.RealCompare.one_le_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:07:39.415885+00:00
-- url     : https://prove2.me/submissions/8b9015bf-c612-430c-be1e-db9eb0a314c0

import Mathlib
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_UniformityLowerBounds
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_09.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevel
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Definitions.hex_40.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeisLinear
import Theorems.hex_f2.hex_ae.Thm_GlobalTheory_RealCompare_big_iff
import Theorems.hex_fc.hex_e8.Thm_GlobalTheory_RealCompare_seven_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealCompare
open GlobalTheory.IndefiniteRowSideFullHecke.UniformityLowerBounds hiding fn PsiNorm
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
attribute [instance] Change.fin Change.ne
namespace GlobalTheory.RealCompare
theorem _root_.solution {S : ThetaSys o Ω} (Z : Realisation S) (hg : 1 ≤ S.g) : 1 ≤ Z.j := by
  have h := ((big_iff S (seven_le Z.prime Z.two_le Z.N_eq)).2 Z.bounds).2.2
  by_contra h0
  have hr : S.r = 1 := by rw [Z.r_eq, show Z.j = 0 by omega, pow_zero]
  have h1 : S.N ≤ S.N ^ S.g := Nat.le_self_pow (by omega) _
  have h2 := Nat.factorial_pos S.g
  rw [hr] at h
  nlinarith
end GlobalTheory.RealCompare
