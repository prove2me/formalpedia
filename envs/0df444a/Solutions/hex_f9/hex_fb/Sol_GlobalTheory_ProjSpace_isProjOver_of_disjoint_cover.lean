-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_of_disjoint_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:20:08.867615+00:00
-- url     : https://prove2.me/submissions/c7c51f6a-2c86-408a-9fde-270874bf08f0

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_b9.hex_fb.Thm_P2M_GlobalTheory_ProjSpace_linear__str_46b4411a7448
import Theorems.hex_4b.hex_7a.Thm_GlobalTheory_ProjSpace_isProjOver_sigmaDesc
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_42.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isIso_comp
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [reassoc] GlobalTheory.ProjSpace.linearι_str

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
theorem _root_.solution {ι : Type} [Finite ι] (f : Y ⟶ Sp R) (U : ι → Y.Opens) (hU : ⨆ i, U i = ⊤)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (h : ∀ i, IsProjOver ((U i).ι ≫ f)) : IsProjOver f := by
  have h1 : IsOpenImmersion (Sigma.desc fun i => (U i).ι) :=
    isOpenImmersion_sigmaDesc _ _ fun i j hij => by
      simpa [Function.onFun, ← Opens.coe_disjoint] using hd hij
  have : IsIso (Sigma.desc fun i => (U i).ι) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (top_le_iff.1 fun y _ => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ y))
      exact ⟨Sigma.ι (fun i => (U i).toScheme) i ⟨y, hi⟩, (Scheme.Hom.comp_apply _ _ _).symm.trans
        (by rw [Sigma.ι_desc]; rfl)⟩)
  refine isProjOver_of_isIso_comp (Sigma.desc fun i => (U i).ι) ?_
  convert isProjOver_sigmaDesc _ h using 1
  exact Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
end GlobalTheory.ProjSpace
