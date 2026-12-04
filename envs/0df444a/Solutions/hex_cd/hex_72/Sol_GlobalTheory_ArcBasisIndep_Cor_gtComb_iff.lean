-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.Cor.gtComb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:51.976486+00:00
-- url     : https://prove2.me/submissions/7bda91cf-44df-4cab-9dd5-9f4d69e9e8b5

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_de.hex_34.Thm_GlobalTheory_ArcBasisIndep_gtComb_unique
import Theorems.hex_83.hex_19.Thm_GlobalTheory_ArcBasisIndep_tr_isZero
import Theorems.hex_0b.hex_ca.Thm_GlobalTheory_ArcBasisIndep_tr_isAdd
import Theorems.hex_df.hex_44.Thm_GlobalTheory_ArcBasisIndep_tr_of_isPull
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_ArcBasisIndep_Cor_left_unique
import Theorems.hex_21.hex_23.Thm_GlobalTheory_ArcBasisIndep_Cor_right_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_39.hex_41.Thm_GlobalTheory_ConstLie_Tr_cancel
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LieCombBaseChange_epsScale_over
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam Formalism.L2.Pj
variable {A : Type} [CommRing A] [IsDomain A] {D₀ D₁ : DegPre A} (p : IsPullDeg (RingHom.id A) D₀ D₁)
variable {p}
namespace GlobalTheory.ArcBasisIndep
namespace Cor
theorem _root_.solution (hG : GlobalFnsSt) {m : ℕ} (cf : Fin m → A) {u' : Fin m → GtPt D₁ (epsR A)}
    {u : Fin m → GtPt D₀ (epsR A)} {ν' : GtPt D₁ (epsR A)} {ν : GtPt D₀ (epsR A)} (hu : ∀ i, Cor p (u' i) (u i))
    (h : Cor p ν' ν) : GtComb cf u' ν' ↔ GtComb cf u ν := by
  choose Φ hΦ using exists_cor_left p hG
  have key : ∀ ξ, GtComb cf u ξ → GtComb cf u' (Φ ξ) := by
    rintro _ ⟨s, q, hs, q0, qs, rfl⟩
    refine ⟨fun i => Φ (s i), fun i => Φ (q i), fun i => ?_,
      tr_isZero (grp p) p.xe.symm.surjective over_id (hΦ _) q0,
      fun i => tr_isAdd hG (grp p) p.w_gen p.xe.symm.surjective over_id (hΦ _) (hΦ _) (hΦ _) (qs i), rfl⟩
    exact Tr.cancel (grp p) p.xe.symm.surjective (hu i) (tr_of_isPull (hΦ (s i)) (hs i))
      (Over.homMk (spMap (epsScaleR (cf i))) (LieCombBaseChange.epsScale_over _))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨fun H => ?_, fun H => (hΦ ν).left_unique h ▸ key ν H⟩
  obtain ⟨ξ, hξ⟩ := exists_gtComb cf u
  have e := gtComb_unique (key ξ hξ) H
  exact (e ▸ hΦ ξ : Cor p ν' ξ).right_unique h ▸ hξ
end Cor
end GlobalTheory.ArcBasisIndep
