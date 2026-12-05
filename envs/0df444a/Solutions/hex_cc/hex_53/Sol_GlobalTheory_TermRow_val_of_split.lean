-- Prove2me | solution 1 for GlobalTheory.TermRow.val_of_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:10.256164+00:00
-- url     : https://prove2.me/submissions/4a5df0c7-7a56-484a-9e21-cd8a4e94c846

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution {T : E} (F : Formalism.MainNotions.S.FlagG S r T) (𝔡 : Ideal (𝓞 E)) (Λ L : Submodule (𝓞 E) S.V)
    (f : Fin r → S.V) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hfe : ∀ a b, S.hT (f a) (F.e b) = if a = b then 1 else 0) (hLf : ∀ x ∈ L, ∀ a, S.hT (f a) x = 0)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan (aaI 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaI 𝔡 a)⁻¹) f) :
    ∀ c, ∀ y ∈ Λ, S.hT (f c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E) := by
  intro c
  have hle : Λ ≤ (aaI 𝔡 c : Submodule (𝓞 E) E).comap ((S.hT (f c)).restrictScalars (𝓞 E)) := by
    rw [hΛ]
    refine sup_le (sup_le ?_ ?_) ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, x, hx, rfl⟩
      show S.hT (f c) (x • F.e a) ∈ (aaI 𝔡 c : Submodule (𝓞 E) E)
      rw [map_smul, hfe, smul_eq_mul]
      by_cases h : c = a
      · subst h; simpa using hx
      · rw [if_neg h, mul_zero]; exact Submodule.zero_mem _
    · intro x hx
      show S.hT (f c) x ∈ (aaI 𝔡 c : Submodule (𝓞 E) E)
      rw [hLf x hx c]; exact Submodule.zero_mem _
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, x, hx, rfl⟩
      show S.hT (f c) (x • f a) ∈ (aaI 𝔡 c : Submodule (𝓞 E) E)
      rw [map_smul, hff, smul_zero]; exact Submodule.zero_mem _
  intro y hy; exact hle hy
