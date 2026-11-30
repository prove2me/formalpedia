-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.chi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:49.575983+00:00
-- url     : https://prove2.me/submissions/7a95c155-b51b-44c2-951e-c21bb07671d9

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_03.hex_5a.Thm_PositivityTheory_Xgn_JetKernelRank_pair_mul
import Theorems.hex_3b.hex_04.Thm_PositivityTheory_Xgn_JetKernelRank_chi_one
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {k : Type} [Field k]
  {t : SAB H (Sp k)} {d : ℕ} (g : GermAt t (𝟙 (Sp k)) d) {R : Type} [CommRing R] [Algebra k R]
variable {K : Type} [Fintype K] {φ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
  (w : LB.Gen (LB.LinComb t.PP.L φ ε))
variable {w}
variable {f f' : t.G ⟶ t.G} [IsMonHom f] [IsMonHom f'] (hA : IsAbelianScheme t.G) (hw : w.IsGen)
  (hW : AdSum f f' φ ε)
include hw hW
include hA
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution (h : Chi w (1 : Ov k R ⟶ t.G) 1 1) {x y v : Ov k R ⟶ t.G} (hx : x ≫ f = 1) (hv : v ≫ f' = 1)
    {c c' : R} (h₁ : Chi w y v c) (h₂ : Chi w x v c') : Chi w (y * x) v (c * c') := fun T ρ z J hJ => by
  have e := congrArg Units.val (pair_mul hA t.PP.isLB hw hW (ρ ≫ x) (ρ ≫ y) (ρ ≫ v)
    (by rw [Category.assoc, hx, MonObj.comp_one]) (by rw [Category.assoc, hv, MonObj.comp_one]) hJ)
  have e' := (chi_one hA hw hW h v).2 T ρ z J hJ
  rw [MonObj.comp_one, cst_one] at e'
  rw [Units.val_mul, Units.val_mul, e', h₁ T ρ z J hJ, h₂ T ρ z J hJ, _root_.mul_one] at e
  rw [MonObj.comp_mul, e, cst_mul]
end PositivityTheory.Xgn.JetKernelRank
