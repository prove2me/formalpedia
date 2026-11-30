-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.MirCol.colEquiv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:20:33.92035+00:00
-- url     : https://prove2.me/submissions/5d5c374b-90ca-4bec-be6a-140039977eec

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Theorems.hex_a8.hex_df.Thm_GlobalTheory_CuspGeneric_MirCol_colAct_rat
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
open GlobalTheory.CuspGeneric.MirCol
variable {E : Type} [Field E] [NumberField E] {a k : ℕ}
namespace GlobalTheory.CuspGeneric.MirCol
theorem _root_.solution (γ : GL (Fin a) E)
    (hγ : ∀ i l : Fin a, k ≤ (i : ℕ) → γ.val i l = (1 : Matrix (Fin a) (Fin a) E) i l)
    (x : UnipotentBlockColumnIndex a k k → Ad E) : colAct (ratGL E a γ).val x ∈ ratV E (UnipotentBlockColumnIndex a k k) ↔ x ∈ ratV E (UnipotentBlockColumnIndex a k k) := by
  have key : ∀ (δ : GL (Fin a) E) (y : UnipotentBlockColumnIndex a k k → Ad E), y ∈ ratV E (UnipotentBlockColumnIndex a k k) →
      colAct (ratGL E a δ).val y ∈ ratV E (UnipotentBlockColumnIndex a k k) := by
    rintro δ _ ⟨c, rfl⟩
    exact ⟨colAct δ.val c, (colAct_rat δ c).symm⟩
  refine ⟨fun h => ?_, key γ x⟩
  have h2 := key γ⁻¹ _ h
  rwa [colAct_colAct (ratGL_rows _ (inv_rows γ hγ)) (ratGL_rows _ hγ)
    (by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])] at h2
end GlobalTheory.CuspGeneric.MirCol
