-- Prove2me | solution 1 for GlobalTheory.ProjSpace.appLE_pt_formOn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:36:12.253202+00:00
-- url     : https://prove2.me/submissions/7d3cb786-2adc-4c72-a60e-8c5864e39940

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c8.hex_8e.Thm_GlobalTheory_QCoh_Qcqs_baseRingHom_comp_SpecMap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_57.hex_86.Thm_P2M_ReciprocityTheory_AnForm_R_eval__mul_const_of_isHomogeneous_b3d59a203a6a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
    {W : (Sp A).Opens} (i : Fin (N + 1)) (h : W ≤ pt c v hv ⁻¹ᵁ chart R N i) {n : ℕ}
    {f : MvPolynomial (Fin (N + 1)) R} (hf : f.IsHomogeneous n) :
    ((pt c v hv).appLE (chart R N i) W h).hom (formOn (chart R N i) i le_rfl n f hf) * fnOn W (v i) ^ n =
      fnOn W (eval₂ c v f) := by
  have e := congrArg (fun t => t f) (appLE_comp_aeval_ratio (φ := pt c v hv) (hi := h))
  have e' : (baseRingHom (pt c v hv ≫ PSpace.str R N) W).hom = (fnOn W).comp c := by
    rw [pt_str]
    exact congrArg CommRingCat.Hom.hom
      (baseRingHom_comp_SpecMap (𝟙 (Sp A)) (CommRingCat.ofHom c) W)
  rw [e'] at e
  rw [formOn_eq_aeval, eval₂_comp_left]
  refine (congrArg (· * _) e).trans ?_
  refine (ReciprocityTheory.AnForm.R.eval₂_mul_const_of_isHomogeneous ((fnOn W).comp c)
    (pullRatio (pt c v hv) W i h) (fnOn W (v i)) hf).symm.trans ?_
  exact congrArg (fun w => eval₂ ((fnOn W).comp c) w f) (funext fun j => pullRatio_pt_mul c v hv i j h)
end GlobalTheory.ProjSpace
