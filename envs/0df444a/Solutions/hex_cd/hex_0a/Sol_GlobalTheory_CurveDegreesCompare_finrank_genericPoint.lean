-- Prove2me | solution 1 for GlobalTheory.CurveDegreesCompare.finrank_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:48:06.719725+00:00
-- url     : https://prove2.me/submissions/7a93864a-619d-45fb-82a9-3159d83c88f0

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_of_isOpenImmersion
import Theorems.hex_45.hex_38.Thm_GlobalTheory_CurveDegreesCompare_finrank_appTop_eq
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CurveDegreesCompare
namespace GlobalTheory.CurveDegreesCompare
theorem _root_.solution {C' C : Scheme.{0}} [IsIntegral C'] [IsIntegral C] (π : C' ⟶ C)
    [IsAffineHom π] (h : π (genericPoint C') = genericPoint C) :
    π.finrank (genericPoint C) = π.residueDegree (genericPoint C') := by
  let ι := C.affineOpenCover.f (C.affineOpenCover.idx (genericPoint C))
  let t := (C.affineOpenCover.covers (genericPoint C)).choose
  have ht : ι t = genericPoint C := (C.affineOpenCover.covers (genericPoint C)).choose_spec
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := ι) _ t
    (h.trans ht.symm)
  haveI : Nonempty _ := ⟨t⟩
  haveI := isIntegral_of_isOpenImmersion ι
  haveI : Nonempty ↥(pullback π ι) := ⟨y⟩
  haveI := isIntegral_of_isOpenImmersion (pullback.fst π ι)
  haveI : IsAffine (pullback π ι) := isAffine_of_isAffineHom (pullback.snd π ι)
  have e₀ := genericPoint_eq_of_isOpenImmersion ι
  have e₁ := genericPoint_eq_of_isOpenImmersion (pullback.fst π ι)
  have e₂ : pullback.snd π ι (genericPoint _) = genericPoint _ :=
    ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, e₁, h, e₀])
  have e₃ : t = genericPoint _ := ι.isOpenEmbedding.injective (ht.trans e₀.symm)
  have e₄ := residueDegree_comp (pullback.fst π ι) π (genericPoint _)
  rw [pullback.condition, residueDegree_comp, residueDegree_of_isOpenImmersion,
    residueDegree_of_isOpenImmersion (pullback.fst π ι), e₁, one_mul, mul_one] at e₄
  change (pullback.snd π ι).appTop.hom.finrank ((Scheme.isoSpec _).hom t) = _
  rw [e₃, finrank_appTop_eq _ e₂, e₄]
end GlobalTheory.CurveDegreesCompare
