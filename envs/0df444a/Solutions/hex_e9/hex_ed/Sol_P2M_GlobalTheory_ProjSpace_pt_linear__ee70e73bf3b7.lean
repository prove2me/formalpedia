-- Prove2me | solution 1 for P2M_GlobalTheory_ProjSpace_pt_linear__ee70e73bf3b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:48.448865+00:00
-- url     : https://prove2.me/submissions/edccec47-cc60-4dbe-8d9c-72f4f21c6719

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_08.hex_89.Thm_GlobalTheory_ProjPoint_ofHom_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution {M : ℕ} {e : Fin (N + 1) → Fin (M + 1)} (he : Function.Injective e) (c : R →+* A)
    (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
    (hw : Ideal.span (Set.range (Function.extend e v 0)) = ⊤) :
    pt c v hv ≫ linearι R he = pt c (Function.extend e v 0) hw := by
  refine (ProjPoint.ofHom_map _ _ _ _).trans ?_
  unfold pt
  congr 1
  refine ringHom_ext (fun r => ?_) (fun k => ?_)
  · exact (congrArg (eval₂Hom c v) (killCompl_C he r)).trans ((eval₂Hom_C _ _ r).trans (eval₂Hom_C _ _ r).symm)
  · rw [eval₂Hom_X']
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      rw [he.extend_apply]
      exact (congrArg (eval₂Hom c v) ((congrArg (killCompl he) (rename_X e i).symm).trans
        (killCompl_rename_app he _))).trans (eval₂Hom_X' _ _ i)
    · rw [Function.extend_apply' _ _ _ hk]
      exact (congrArg (eval₂Hom c v) ((aeval_X _ k).trans (dif_neg hk))).trans (map_zero _)
end GlobalTheory.ProjSpace
