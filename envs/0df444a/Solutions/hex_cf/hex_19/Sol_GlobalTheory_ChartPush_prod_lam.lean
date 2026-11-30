-- Prove2me | solution 1 for GlobalTheory.ChartPush.prod_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:05:21.100467+00:00
-- url     : https://prove2.me/submissions/db46c4b0-b556-4581-b0de-f639cafccce4

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_39.hex_35.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cube__6ab39bbe7291
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
namespace GlobalTheory.ChartPush
theorem _root_.solution {T T' : Over X} (σ : T' ⟶ T) (a b : T ⟶ t.G) {U : Type} [CommGroup U]
    (h : (T'.left ⟶ t.G.left) → U) :
    ∏ I : ULift.{0} (Finset (Fin 2)), h (σ.left ≫ cφG t ![a, b] I) ^ cε 2 I = lam (fun p : T' ⟶ t.G => h p.left) (σ ≫ a) (σ ≫ b) := by
  refine Eq.trans (Finset.prod_congr rfl fun I _ => congrArg (fun q => h q ^ cε 2 I) ?_) (prod_cube₂ (σ ≫ a) (σ ≫ b) h)
  refine congrArg (fun q => q.left) ((psum_hom (preHom σ) ![a, b] I.down).trans
      (congrArg (fun q => psum t.G q I.down) (funext fun i => ?_)))
  fin_cases i <;> rfl
end GlobalTheory.ChartPush
