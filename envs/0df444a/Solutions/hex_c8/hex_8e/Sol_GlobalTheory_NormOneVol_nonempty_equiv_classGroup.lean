-- Prove2me | solution 1 for GlobalTheory.NormOneVol.nonempty_equiv_classGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:14:04.91118+00:00
-- url     : https://prove2.me/submissions/2310774f-a3ad-4238-bf08-2294d7f03a61

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_60.hex_45.Thm_GlobalTheory_NormOneVol_mulVec_one
import Theorems.hex_cb.hex_f9.Thm_GlobalTheory_NormOneVol_gl_one_ne_zero
import Theorems.hex_1e.hex_f0.Thm_GlobalTheory_NormOneVol_exists_gl_one
import Theorems.hex_a6.hex_bd.Thm_GlobalTheory_NormOneVol_exists_ideal
import Theorems.hex_c2.hex_7f.Thm_GlobalTheory_NormOneVol_exists_lattice
import Theorems.hex_98.hex_6f.Thm_GlobalTheory_NormOneVol_mul_principal_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable {E : Type} [Field E] [NumberField E]
open scoped nonZeroDivisors
namespace GlobalTheory.NormOneVol
theorem _root_.solution :
    Nonempty (Quot (fun Λ Λ' : {Λ : Submodule (𝓞 E) (Fin 1 → E) // Submodule.IsLattice E Λ} =>
      ∃ γ : GL (Fin 1) E, ∀ y, (γ : Matrix (Fin 1) (Fin 1) E) *ᵥ y ∈ Λ'.1 ↔ y ∈ Λ.1) ≃ ClassGroup (𝓞 E)) := by
  choose ψ hψ using fun Λ : {Λ : Submodule (𝓞 E) (Fin 1 → E) // Submodule.IsLattice E Λ} =>
    exists_ideal Λ.1 Λ.2
  let q := QuotientGroup.mk' (toPrincipalIdeal (𝓞 E) E).range
  have key : ∀ Λ Λ', (∃ γ : GL (Fin 1) E, ∀ y, (γ : Matrix (Fin 1) (Fin 1) E) *ᵥ y ∈ Λ'.1 ↔ y ∈ Λ.1) ↔
      q (ψ Λ) = q (ψ Λ') := by
    intro Λ Λ'
    rw [QuotientGroup.mk'_eq_mk']
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨_, ⟨Units.mk0 _ (gl_one_ne_zero γ), rfl⟩, (mul_principal_eq_iff _ _ _).2 fun t => ?_⟩
      have := hγ (fun _ => t)
      rw [mulVec_one, hψ, hψ] at this
      exact this
    · rintro ⟨_, ⟨c, rfl⟩, h⟩
      obtain ⟨γ, hγ⟩ := exists_gl_one c.ne_zero
      refine ⟨γ, fun y => ?_⟩
      rw [mulVec_one, hψ, hψ, hγ]
      exact (mul_principal_eq_iff _ _ _).1 h _
  refine ⟨(Equiv.ofBijective (Quot.lift (fun Λ => q (ψ Λ)) fun a b h => (key a b).1 h) ⟨?_, ?_⟩).trans
    (ClassGroup.equiv E).symm.toEquiv⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.sound ((key a b).2 h)
  · intro x
    obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨Λ, hΛ, h⟩ := exists_lattice I
    refine ⟨Quot.mk _ ⟨Λ, hΛ⟩, ?_⟩
    show q (ψ ⟨Λ, hΛ⟩) = q I
    congr 1
    ext t
    exact (hψ ⟨Λ, hΛ⟩ fun _ => t).symm.trans (h fun _ => t)
end GlobalTheory.NormOneVol
