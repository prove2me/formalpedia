-- Prove2me | solution 1 for GlobalTheory.ChartPush.val_pe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:26:08.332604+00:00
-- url     : https://prove2.me/submissions/a4897c90-4298-4a1b-aed9-42598a36d9a8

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
import Theorems.hex_cf.hex_19.Thm_GlobalTheory_ChartPush_prod_lam
import Theorems.hex_64.hex_33.Thm_GlobalTheory_FrameAdjSeries_pt_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
namespace GlobalTheory.ChartPush
theorem _root_.solution (he : FrRel w e' e) {Z : Scheme.{0}} {z : Z} {J J'} (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
    {m n : ℕ} (f g : Fin d → MvPolynomial (Fin n × Fin d) S) (r : Z ⟶ Sp (Jet S (Fin n × Fin d) m))
    {a b : jOG x0' d m n ⟶ t'.G}
    (ha : homAt x0' (jetSubstP m (fun p : Fin 1 × Fin d => f p.2)) ≫ x' m = a)
    (hb : homAt x0' (jetSubstP m (fun p : Fin 1 × Fin d => g p.2)) ≫ x' m = b) :
    val (peG t x0 d x e m ![f, g]) r z J = lam (fun p : jOG x0' d m n ⟶ t'.G => om w z J J' (r ≫ p.left)) a b *
      val (peG t' x0' d x' e' m ![f, g]) r z J' := by
  refine (val_pull hJ _ _ _).trans ((he m Z _ z J J' hJ hJ').trans (congrArg₂ (· * ·) ?_ (val_pull hJ' _ _ _).symm))
  have p := prod_lam (homAt x0' (jetSubstP m fun p : Fin 2 × Fin d => (![f, g] : Fin 2 → _) p.1 p.2))
    (jptG t' x0' d x' m (0 : Fin 2)) (jptG t' x0' d x' m (1 : Fin 2)) (fun q => om w z J J' (r ≫ q))
  rw [pt_sub, pt_sub] at p
  subst ha hb
  refine Eq.trans (Finset.prod_congr rfl fun I _ => ?_) p
  exact congrArg (fun q => om w z J J' q ^ cε 2 I) (Category.assoc _ _ _)
end GlobalTheory.ChartPush
