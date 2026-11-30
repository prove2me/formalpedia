-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.normOnto_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:35.192812+00:00
-- url     : https://prove2.me/submissions/d3242876-d037-416b-81c8-a2a34782add2

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Theorems.hex_de.hex_14.Thm_GlobalTheory_exists_mul_invol_eq_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) (hP : P.IsMaximal)
    (hfin : Finite (R ⧸ P)) (hstab : P.comap σ = P) (hne : ∃ b, σ b - b ∉ P) : NormOnto σ P := by
  rintro u hu -
  haveI := hP
  haveI := hfin
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  have hle : P ≤ P.comap σ := by rw [hstab]
  let τ : R ⧸ P →+* R ⧸ P := Ideal.quotientMap P σ hle
  have hτ : ∀ a, τ (Ideal.Quotient.mk P a) = Ideal.Quotient.mk P (σ a) := fun a => Ideal.quotientMap_mk
  have hinv : Function.Involutive τ := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hτ, hτ, hσ]
  have hne' : ∃ b : R ⧸ P, τ b ≠ b := by
    obtain ⟨b, hb⟩ := hne
    refine ⟨Ideal.Quotient.mk P b, ?_⟩
    rw [hτ, Ne, Ideal.Quotient.eq]
    exact hb
  obtain ⟨a, ha⟩ := GlobalTheory.exists_mul_invol_eq_of_fixed (R ⧸ P) τ hinv hne' (Ideal.Quotient.mk P u)
    (by rw [hτ, hu])
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨x, ?_⟩
  rw [← Ideal.Quotient.eq, map_mul, ← hτ]
  exact ha
end GlobalTheory.NormSurjMod
