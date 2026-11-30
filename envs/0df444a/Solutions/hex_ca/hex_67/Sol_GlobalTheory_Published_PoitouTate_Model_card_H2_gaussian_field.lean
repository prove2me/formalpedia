-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.card_H2_gaussian_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:07.284386+00:00
-- url     : https://prove2.me/submissions/b8461942-be58-401e-a2e6-55dfd8a09d2d

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_7e.hex_cd.Thm_GlobalTheory_Published_PoitouTate_Model_exists_data
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution (h : PoitouTateTotallyComplex) (v : HeightOneSpectrum (𝓞 Qi)) :
    Nat.card (H2 (muLoc Qi 2 2 (placeOf (AlgebraicClosure Qi) v))) = 4 := by
  obtain ⟨ζ, hζ, -⟩ := exists_data Qi (AlgebraicClosure Qi) 2 2
  obtain ⟨inv, hinv, -⟩ := h Qi (AlgebraicClosure Qi) 2 2 (by norm_num) ζ hζ
  rw [Nat.card_eq_of_bijective _ (hinv.1 _ v (isPlaceOver_placeOf _ v)).1]
  simp
end GlobalTheory.Published.PoitouTate.Model
