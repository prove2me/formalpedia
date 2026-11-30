-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.ev_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:07.418153+00:00
-- url     : https://prove2.me/submissions/a6f38e86-ce6b-42e0-8e53-4e7cb18e13ef

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution (x : Sp ℂ ⟶ Y) (F : Y ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ F ⁻¹ᵁ U) (h' : ⊤ ≤ (x ≫ F) ⁻¹ᵁ U)
    (f : Γ(X, U)) : ev x (F ⁻¹ᵁ U) h ((F.app U).hom f) = ev (x ≫ F) U h' f :=
  (congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (t.hom f)) (Scheme.Hom.comp_appLE x F U ⊤ h')).symm
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
