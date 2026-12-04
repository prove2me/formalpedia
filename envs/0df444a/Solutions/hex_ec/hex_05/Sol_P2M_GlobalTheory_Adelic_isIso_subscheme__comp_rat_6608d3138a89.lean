-- Prove2me | solution 1 for P2M_GlobalTheory_Adelic_isIso_subscheme__comp_rat_6608d3138a89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:29.940425+00:00
-- url     : https://prove2.me/submissions/b19ed853-a014-4f9d-8878-9da4ca3013a1

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_a5.hex_8e.Thm_GlobalTheory_Adelic_isIso_of_ringEquiv_rat
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
namespace GlobalTheory.Adelic
theorem _root_.solution {Y : Scheme.{0}} (f : Y ⟶ Sp ℚ) (I : Y.IdealSheafData) (W : Y.affineOpens)
    (hW : ∀ y ∈ I.support, y ∈ W.1) (g : Γ(Y, W.1) →+* ℚ) (hg : RingHom.ker g = I.ideal W) :
    IsIso (I.subschemeι ≫ f) := by
  have ht : I.subschemeι ⁻¹ᵁ W.1 = ⊤ := top_le_iff.1 fun z _ => hW _ (I.range_subschemeι.le ⟨z, rfl⟩)
  have ha : IsAffineOpen (⊤ : I.subscheme.Opens) := ht ▸ W.2.preimage I.subschemeι
  have : IsAffine I.subscheme := by
    have : IsAffine (⊤ : I.subscheme.Opens) := ha
    exact .of_isIso I.subscheme.topIso.inv
  have hs : Function.Surjective g := fun q => ⟨((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appLE ⊤ W.1 le_top).hom q,
    congrArg (fun t : ℚ →+* ℚ => t q) (Subsingleton.elim (g.comp ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appLE ⊤ W.1 le_top).hom) (RingHom.id ℚ))⟩
  have e : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ W.1) ≃+* ℚ :=
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι_app_surjective W)).symm.trans
      ((Ideal.quotEquivOfEq ((I.ker_subschemeι_app W).trans hg.symm)).trans
        (RingHom.quotientKerEquivOfSurjective hs))
  exact isIso_of_ringEquiv_rat _ (ht ▸ e)
end GlobalTheory.Adelic
