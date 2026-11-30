-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.isRigAtZero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:39.243704+00:00
-- url     : https://prove2.me/submissions/e913115e-0ccc-45ef-b6ad-a9e707a88369

import Mathlib
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_72.hex_53.Thm_GlobalTheory_ChartCompare_algMap_eq
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_GermSectionCompare_algMap_eq
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
open GlobalTheory GlobalTheory.NablaPinCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues GlobalTheory.GermSectionCompare
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d : ℕ} {j : JetPts t.G x0 d}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution (eL : FrameL t.G x0 t.PP.L j)
    (htr : ∀ m y J, Good t.PP.L y J → val (eL (m + 1)) (ρT x0 d m).left y J = val (eL m) (𝟙 _) y J)
    {act : 𝓞 E → Germ.Pt S 1 d} {e : ∀ m, FrTyG t x0 d (chartEquiv t x0 j) m} {wP : PrimTyG t}
    (h0 : LB.Gen.Corr t.PP.L _ _ _ _ (eL 0) (eLG t x0 d (chartEquiv t x0 j) act e wP 0)) :
    IsRigAtZero t.PP eL ↔ Rig0G t x0 d (chartEquiv t x0 j) act e wP := by
  have hL := t.PP.isLB
  have k0 : ∀ y J, Good t.PP.L y J →
      val (LB.pullGen t.PP.L _ _ (eL 0) (algMap x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) (𝟙 _) y J =
      val (LB.pullGen t.PP.L _ _ (eLG t x0 d (chartEquiv t x0 j) act e wP 0)
        (homAt x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) (𝟙 _) y J := fun y J hJ =>
    (val_pull hJ _ _ _).trans ((val_corr hJ h0 _).trans (val_pull hJ _ _ _).symm)
  refine ⟨fun h => corr_of_val hL fun y J hJ => (k0 y J hJ).symm.trans (val_corr hJ (h 0) _), fun h m => ?_⟩
  induction m with
  | zero => exact corr_of_val hL fun y J hJ => (k0 y J hJ).trans (val_corr hJ h _)
  | succ m ih =>
    have hc : LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ (eL (m + 1)) (ρT x0 d m).left) (eL m) :=
      corr_of_val hL fun y J hJ => (val_pull hJ _ _ _).trans
        ((congrArg (fun r => val (eL (m + 1)) r y J) (Category.id_comp _)).trans (htr m y J hJ))
    have ha : homAt x0 (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) ≫ ρT x0 d m =
        homAt x0 (jetAug : Jet S (Fin 1 × Fin d) (m + 1) →ₐ[S] S) := by
      rw [homAt_comp]
      exact congrArg (homAt x0) (jet_hom_ext fun s => rfl)
    refine corr_of_val hL fun y J hJ => Eq.trans ?_ (val_corr hJ ih _)
    refine (val_pull hJ _ _ _).trans (Eq.trans ?_ ((val_pull hJ _ _ _).trans (val_corr hJ hc _).symm).symm)
    refine Eq.trans (congrArg (fun r => val (eL (m + 1)) r y J) ?_) (val_pull hJ _ _ _).symm
    rw [Category.assoc, algMap_eq, algMap_eq, ← Over.comp_left, ha]
end GlobalTheory.NablaPinCompare
