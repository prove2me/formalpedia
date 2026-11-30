-- Prove2me | solution 1 for GlobalTheory.LatDom.exists_mul_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:48:24.718369+00:00
-- url     : https://prove2.me/submissions/db1933a2-b910-4519-87c3-ade5a1a51e55

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_59.hex_d7.Thm_GlobalTheory_LatDom_detNorm_emb_mul_pos
import Theorems.hex_9b.hex_c0.Thm_GlobalTheory_LatDom_finite_orbit
import Theorems.hex_d5.hex_21.Thm_GlobalTheory_LatDom_key_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Submodule.IsLattice E Λ) (x : MatInf E j)
    (hx : 0 < detNorm E j x) : ∃ γ ∈ autSub Λ, emb γ * x ∈ dom Λ := by
  have h1 : (1 : GL (Fin j) E) ∈ {γ : GL (Fin j) E | γ ∈ autSub Λ ∧ nrm (emb γ * x) ≤ nrm x} :=
    ⟨one_mem _, by rw [emb_one_mul]⟩
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image _ (fun γ => key (emb γ * x)) (finite_orbit Λ hΛ x hx (nrm x))
    ⟨1, h1⟩
  refine ⟨γ, hγ.1, (detNorm_emb_mul_pos γ x).2 hx, fun δ => ?_⟩
  rw [← matInf_mul_assoc, ← emb_mul]
  by_cases h : nrm (emb ((δ : GL (Fin j) E) * γ) * x) ≤ nrm x
  · exact hmin _ ⟨mul_mem δ.2 hγ.1, h⟩
  · exact key_le.2 (Or.inl (hγ.2.trans_lt (not_le.1 h)))
end GlobalTheory.LatDom
