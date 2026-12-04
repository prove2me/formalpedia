-- Prove2me | solution 1 for GlobalTheory.ValForm.logb_of_hasVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:34:00.479942+00:00
-- url     : https://prove2.me/submissions/c595e08f-b026-4080-a88d-ba32d3643e51

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ValForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
omit [IsDiscreteValuationRing V]
namespace GlobalTheory.ValForm
theorem _root_.solution {a : V} {n : ℤ} (hn : 0 ≤ n) (ha : HasVal ϖ (algebraMap V (FractionRing V) a) n)
    {C : Type} [NormedField C] (f : V →+* C) (hf : ∀ a, ‖f a‖ ≤ 1) (p : ℝ) :
    Real.logb p ‖f a‖ = n * Real.logb p ‖f ϖ‖ := by
  obtain ⟨u, hu⟩ := ha
  lift n to ℕ using hn
  rw [zpow_natCast, ← map_pow, ← map_mul] at hu
  rw [IsFractionRing.injective V (FractionRing V) hu, map_mul, norm_mul, GlobalTheory.PeriodBalance.norm_unit f hf u,
    _root_.mul_one, map_pow, norm_pow, Real.logb_pow, Int.cast_natCast]
end GlobalTheory.ValForm
