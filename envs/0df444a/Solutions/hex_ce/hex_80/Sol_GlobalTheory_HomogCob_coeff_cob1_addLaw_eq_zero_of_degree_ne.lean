-- Prove2me | solution 1 for GlobalTheory.HomogCob.coeff_cob1_addLaw_eq_zero_of_degree_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:02.733685+00:00
-- url     : https://prove2.me/submissions/01844446-6f8e-41bf-a14c-9c45d8640f8d

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Theorems.hex_96.hex_93.Thm_GlobalTheory_HomogCob_hom_subst
import Theorems.hex_23.hex_0f.Thm_GlobalTheory_HomogCob_hom_X
import Theorems.hex_19.hex_be.Thm_GlobalTheory_HomogCob_hom_sub
import Theorems.hex_ba.hex_0e.Thm_GlobalTheory_HomogCob_hom_addLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.HomogCob
theorem _root_.solution (d N : ℕ) (f : MvPowerSeries (Fin d) R)
    (hf : ∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α f = 0) :
    ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ (cob1 (addLaw R d) f) = 0 := by
  unfold cob1 inL inR
  exact hom_sub (hom_sub (hom_subst (hom_addLaw d) hf) (hom_subst (fun _ => hom_X _) hf))
    (hom_subst (fun _ => hom_X _) hf)
end GlobalTheory.HomogCob
