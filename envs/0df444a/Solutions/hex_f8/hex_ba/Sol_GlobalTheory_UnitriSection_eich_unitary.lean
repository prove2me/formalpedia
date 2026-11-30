-- Prove2me | solution 1 for GlobalTheory.UnitriSection.eich_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:22.089233+00:00
-- url     : https://prove2.me/submissions/1f0b61f0-6790-4938-8c79-8a34d3bdf6b5

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_29.hex_d8.Thm_GlobalTheory_UnitriSection_hf_add_l
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_UnitriSection_hf_smul_l
import Theorems.hex_1d.hex_e3.Thm_GlobalTheory_UnitriSection_hf_add_r
import Theorems.hex_32.hex_ae.Thm_GlobalTheory_UnitriSection_hf_smul_r
import Theorems.hex_8c.hex_11.Thm_GlobalTheory_UnitriSection_hf_symm
import Theorems.hex_a3.hex_89.Thm_GlobalTheory_UnitriSection_eich_mulVec
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hs : ∀ a, s (s a) = a) (hJ : ∀ i j, s (J j i) = J i j) (u w : Fin n → A)
    (c : A) (huu : Formalism.UG.hform s J u u = 0) (huw : Formalism.UG.hform s J u w = 0)
    (hc : c + s c + Formalism.UG.hform s J w w = 0) :
    Formalism.UG.cT s (eich s J u w c) * J * eich s J u w c = J := by
  have hwu : Formalism.UG.hform s J w u = 0 := by rw [← hf_symm s J hs hJ, huw, map_zero]
  have key : ∀ x y, Formalism.UG.hform s J (eich s J u w c *ᵥ x) (eich s J u w c *ᵥ y)
      = Formalism.UG.hform s J x y := by
    intro x y
    have hxu : Formalism.UG.hform s J x u = s (Formalism.UG.hform s J u x) := (hf_symm s J hs hJ u x).symm
    have hxw : Formalism.UG.hform s J x w = s (Formalism.UG.hform s J w x) := (hf_symm s J hs hJ w x).symm
    rw [eich_mulVec, eich_mulVec]
    simp only [hf_add_l, hf_add_r, hf_smul_l, hf_smul_r, map_sub, map_mul, huu, huw, hwu, hxu, hxw]
    linear_combination (s (Formalism.UG.hform s J u x) * Formalism.UG.hform s J u y) * hc
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  rw [Formalism.UG.P.hform_mulVec, Formalism.UG.P.hform_single, Formalism.UG.P.hform_single] at this
  exact this
end GlobalTheory.UnitriSection
