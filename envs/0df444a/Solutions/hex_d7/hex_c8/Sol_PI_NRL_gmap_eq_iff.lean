-- Prove2me | solution 1 for PI.NRL.gmap_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:33.368895+00:00
-- url     : https://prove2.me/submissions/1d708951-7731-4f70-9f32-cbe6c0f9fb91

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct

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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.NRL
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) (Λ : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap n Λ = Λ ↔ (∀ y ∈ Λ, n y ∈ Λ) ∧ (∀ y ∈ Λ, ∃ w ∈ Λ, n w = y) := by
  unfold Formalism.HermitianLatticesTheory.gmap
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [← h]
      exact Submodule.mem_map_of_mem hy
    · rw [← h] at hy
      obtain ⟨w, hw, hwy⟩ := Submodule.mem_map.mp hy
      exact ⟨w, hw, hwy⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      exact h1 w hw
    · intro y hy
      obtain ⟨w, hw, hwy⟩ := h2 y hy
      exact Submodule.mem_map.mpr ⟨w, hw, hwy⟩
end PI.NRL
