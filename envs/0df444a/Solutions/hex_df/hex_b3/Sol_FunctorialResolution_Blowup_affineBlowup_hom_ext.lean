-- Prove2me | solution 1 for FunctorialResolution.Blowup.affineBlowup_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:08:35.6475+00:00
-- url     : https://prove2.me/submissions/8efa13f4-dfc4-477f-8f70-d3e1d242f7ca

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Theorems.hex_c7.hex_08.Thm_FunctorialResolution_Blowup_exists_mul_pow_eq_chartRingHom
import Theorems.hex_40.hex_83.Thm_FunctorialResolution_Blowup_chartSectionsRingHom_chartRingHom
import Theorems.hex_90.hex_4d.Thm_FunctorialResolution_Blowup_preimage_affineBlowupChart_eq_of_toSpec_eq
import Theorems.hex_ce.hex_76.Thm_FunctorialResolution_Blowup_exists_chart_affineOpen_mem_nonZeroDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace FunctorialResolution.Blowup
universe u
private theorem chartSectionsRingHom_mul_pow_eq {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ affineBlowup I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) (n : ℕ) (r : R)
    (hnr : z * chartRingHom I a (a : R) ^ n = chartRingHom I a r) :
    chartSectionsRingHom I h a V hV z * sectionsRingHom (h ≫ AffineBlowup.toSpec I) V (a : R) ^ n
      = sectionsRingHom (h ≫ AffineBlowup.toSpec I) V r := by
  have hpow : chartSectionsRingHom I h a V hV (chartRingHom I a (a : R) ^ n)
      = chartSectionsRingHom I h a V hV (chartRingHom I a (a : R)) ^ n :=
    map_pow (chartSectionsRingHom I h a V hV) (chartRingHom I a (a : R)) n
  have h0 : chartSectionsRingHom I h a V hV (z * chartRingHom I a (a : R) ^ n)
      = chartSectionsRingHom I h a V hV (chartRingHom I a r) := by rw [hnr]
  rw [map_mul, hpow, chartSectionsRingHom_chartRingHom, chartSectionsRingHom_chartRingHom] at h0
  exact h0
private theorem fromSpec_comp_eq_of_toSpec_eq {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ affineBlowup I)
    (he : h₁ ≫ AffineBlowup.toSpec I = h₂ ≫ AffineBlowup.toSpec I)
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h₁ ≫ AffineBlowup.toSpec I)))
    (a : ↥I) (V : W.Opens) (hVaff : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤))
    (hnzd : sectionsRingHom (h₁ ≫ AffineBlowup.toSpec I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    hVaff.fromSpec ≫ h₁ = hVaff.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) := by
    rw [← preimage_affineBlowupChart_eq_of_toSpec_eq h₁ h₂ he hcart a]
    exact hle
  have hTaff : IsAffineOpen (affineBlowupChart I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (affineBlowupChart I a)
  have hcp : chartSectionsRingHom I h₁ a V hle = chartSectionsRingHom I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := exists_mul_pow_eq_chartRingHom I a z
    have k1 := chartSectionsRingHom_mul_pow_eq I h₁ a V hle z n r hnr
    have k2 := chartSectionsRingHom_mul_pow_eq I h₂ a V hle₂ z n r hnr
    rw [← he] at k2
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (k1.trans k2.symm)
  have hmor : (chartSectionsIso I a).hom ≫ h₁.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle
      = (chartSectionsIso I a).hom ≫ h₂.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle
      = h₂.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle
        = (chartSectionsIso I a).inv ≫ (chartSectionsIso I a).hom ≫
            h₁.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (chartSectionsIso I a).inv ≫ (chartSectionsIso I a).hom ≫
            h₂.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle₂ := by rw [hmor]
      _ = h₂.appLE (affineBlowupChart I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ hTaff hVaff hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ hTaff hVaff hle₂
  rw [← E₁, ← E₂, happ]
end FunctorialResolution.Blowup
end
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
namespace FunctorialResolution.Blowup
theorem _root_.solution {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ affineBlowup I)
    (he : h₁ ≫ AffineBlowup.toSpec I = h₂ ≫ AffineBlowup.toSpec I)
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h₁ ≫ AffineBlowup.toSpec I))) :
    h₁ = h₂ := by
  classical
  choose aa VV hmem hle hnzd using exists_chart_affineOpen_mem_nonZeroDivisors I h₁ hcart
  refine (openCoverBySpecOfIsAffineOpen (fun w => (VV w : W.Opens)) (fun w => (VV w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact fromSpec_comp_eq_of_toSpec_eq h₁ h₂ he hcart (aa w) ((VV w : W.Opens)) (VV w).2
    (hle w) (hnzd w)
end FunctorialResolution.Blowup
