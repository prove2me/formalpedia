-- Prove2me | solution 1 for GlobalTheory.CM.LieGlue.isVecOver_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:25:04.836516+00:00
-- url     : https://prove2.me/submissions/f8c35e7f-415c-46f8-aa24-2dd305dc26c6

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
variable {R K : Type} [CommRing R] [Field K] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {A : Over (Sp K)} [GrpObj A]
  [IsCommMonObj A] {g : R →+* K} {ψ : A.left ⟶ G.left} {n : ℕ} {e : Fin n → (epsR R ⟶ G)} {v : Fin n → (epsR K ⟶ A)}
omit [IsCommMonObj G]
namespace GlobalTheory.CM.LieGlue
theorem _root_.solution (hψ : IsGrpPullback A G (spMap g) ψ) (hv : IsLieBasis v) {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ j, ∃ w, IsVecOver g ψ (e j) w ∧ IsLieComb (M j) v w) {a : Fin n → R} {t : epsR R ⟶ G}
    (ht : IsLieComb a e t) (w : epsR K ⟶ A) : IsVecOver g ψ t w ↔ IsLieComb (∑ j, g (a j) • M j) v w := by
  choose e' h₁ h₂ using hM
  have alg := LieComb.lieComb_algebra K A n v hv.1
  refine (lieComb_baseChange R K g G A ψ hψ n e t a e' w h₁ ht).trans ⟨fun h => alg.2.2.1 n M e' _ w h₂ h, fun h => ?_⟩
  obtain ⟨w', hw', -⟩ := (LieComb.lieComb_algebra K A n e' fun j => alg.2.1 _ _ (h₂ j)).1 fun j => g (a j)
  rwa [(alg.1 _).unique h (alg.2.2.1 n M e' _ w' h₂ hw')]
end GlobalTheory.CM.LieGlue
