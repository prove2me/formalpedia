-- Prove2me | solution 1 for GlobalTheory.LatDom.covol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:29.976832+00:00
-- url     : https://prove2.me/submissions/9ef9b010-fdc4-4b94-9e5d-5e1e6045adaf

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_LatDom_measurable_mul_left
import Theorems.hex_66.hex_52.Thm_GlobalTheory_LatDom_mem_autGL
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_LatDom_countable_GL
import Theorems.hex_13.hex_95.Thm_GlobalTheory_LatDom_measurableSet_dom
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_LatDom_exists_mul_mem_dom
import Theorems.hex_79.hex_8f.Thm_GlobalTheory_LatDom_eq_one_of_mem_dom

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
open scoped Pointwise
namespace GlobalTheory.LatDom
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Submodule.IsLattice E Λ) (ν : Measure (MatInf E j))
    (hν : ∀ γ ∈ autSub Λ, ν.map (fun x => emb γ * x) = ν) (h0 : ν {g | 0 < detNorm E j g}ᶜ = 0)
    (A : Set (MatInf E j)) (hA : MeasurableSet A) (hAX : A ⊆ {g | 0 < detNorm E j g})
    (hinv : ∀ γ ∈ autGL E j Λ, ∀ g ∈ A, γ * g ∈ A) : covol (autGL E j Λ) ν A = ν (A ∩ dom Λ) := by
  letI := act Λ
  haveI := countable_GL (E := E) (j := j)
  have : MeasurableConstSMul (autSub Λ) (MatInf E j) := ⟨fun γ => measurable_mul_left _⟩
  have : SMulInvariantMeasure (autSub Λ) (MatInf E j) ν := ⟨fun γ s hs => by
    have h := hν γ γ.2
    conv_rhs => rw [← h]
    rw [Measure.map_apply (measurable_mul_left _) hs]
    rfl⟩
  have hF : IsFundamentalDomain (autSub Λ) (dom Λ) ν := by
    refine IsFundamentalDomain.mk'' (measurableSet_dom Λ).nullMeasurableSet ?_ ?_ ?_
    · filter_upwards [(h0 : ∀ᵐ g ∂ν, g ∈ {g | 0 < detNorm E j g})] with y hy
      obtain ⟨γ, hγ, h⟩ := exists_mul_mem_dom Λ hΛ y hy
      exact ⟨⟨γ, hγ⟩, h⟩
    · intro γ hγ
      refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
      rintro _ ⟨x, hx, rfl⟩ h
      exact hγ (eq_one_of_mem_dom hx h)
    · intro γ
      exact (measurePreserving_smul γ ν).quasiMeasurePreserving
  apply le_antisymm
  · unfold covol
    refine iInf_le_of_le (A ∩ dom Λ) (iInf_le_of_le (hA.inter (measurableSet_dom Λ)) (iInf_le_of_le ?_ le_rfl))
    intro x hx
    obtain ⟨γ, hγ, h⟩ := exists_mul_mem_dom Λ hΛ x (hAX hx)
    have hγ' : emb γ ∈ autGL E j Λ := mem_autGL.2 ⟨γ, hγ, rfl⟩
    exact ⟨emb γ, hγ', hinv _ hγ' x hx, h⟩
  · unfold covol
    refine le_iInf fun D => le_iInf fun _ => le_iInf fun hD => ?_
    rw [hF.measure_eq_tsum D]
    refine le_trans (measure_mono ?_) (measure_iUnion_le _)
    rintro x ⟨hx, hxf⟩
    obtain ⟨_, hγ', h⟩ := hD x hx
    obtain ⟨γ, hγ, rfl⟩ := mem_autGL.1 hγ'
    refine Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩ : autSub Λ)⁻¹, ?_, hxf⟩
    rw [Set.mem_inv_smul_set_iff]
    exact h
end GlobalTheory.LatDom
