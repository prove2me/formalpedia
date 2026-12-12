-- Prove2me | Theorems.hex_1e.hex_ca.Thm_GlobalTheory_EigenFunctional_mul_comm_of_rank_coker
-- name    : GlobalTheory.EigenFunctional.mul_comm_of_rank_coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:47:57.250266+00:00
-- url     : https://prove2.me/theorems/1eca276e-dcec-5920-b8d9-f9d6e7ba8c64
-- title:
--   Eigen Functional: mul comm of rank coker
-- statement:
--   The Eigen Functional construction uses the mul comm of rank coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodsAlgebraicNonzero.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodsAlgebraicNonzero.lean#L16-L58

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatingIntegerStatement
import Definitions.hex_00.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDeRhamEigenspaceCorankLeTwoStatement
import Definitions.hex_13.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicEndomorphismCorankDeRhamStatement
import Definitions.hex_b6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodsAlgebraicNonzero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenFunctional

theorem GlobalTheory.EigenFunctional.mul_comm_of_rank_coker {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (c : K)
    (hrk : Module.rank K (V ⧸ LinearMap.range (T - c • 1)) ≤ 2)
    (hdis : Disjoint (LinearMap.ker (T - c • 1)) (LinearMap.range (T - c • 1)))
    (y₀ : V) (hy : y₀ ≠ 0) (hTy : T y₀ = c • y₀) (f f' : Module.Dual K V) (hf0 : f y₀ = 0) (hf'0 : f' y₀ = 0)
    (hf : ∀ x, f (T x) = c * f x) (hf' : ∀ x, f' (T x) = c * f' x) (x y : V) :
    f x * f' y = f y * f' x := by sorry
