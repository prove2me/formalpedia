-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_freeLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:32.586802+00:00
-- url     : https://prove2.me/submissions/5acb3d84-399f-4a0e-b4b6-fbfdca8e27ed

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {Λ : Type} [CommRing Λ] (α : Λ) {h N : ℕ}
    (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C))
    (hΦ : ∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔
      ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α)))
    (w : (Λ →+* O) → Fin N → C) :
    w ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice (embVal v hv α) N ↔
      ∃ t : Fin h → O, Φ (incl C h t) = w := by
  let j : O →+* v.valuationSubring := (algebraMap O C).codRestrict v.valuationSubring
    fun o => (Valuation.mem_valuationSubring_iff _ _).2 (hv.map_le_one _)
  have hj : Function.Surjective j := fun c => by
    obtain ⟨o, ho⟩ := hv.exists_of_le_one ((Valuation.mem_valuationSubring_iff _ _).1 c.2)
    exact ⟨o, Subtype.ext ho⟩
  have key : ∀ (f : Polynomial O) (σ : Λ →+* O),
      (((f.map j).eval (embVal v hv α σ) : v.valuationSubring) : C) =
        algebraMap O C (f.eval (σ α)) := by
    intro f σ
    have : embVal v hv α σ = j (σ α) := rfl
    rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  constructor
  · intro hw
    have : ∀ i, Φ.symm w i ∈ (algebraMap O C).range := by
      rw [hΦ]
      intro i
      obtain ⟨f, hf⟩ := hw i
      obtain ⟨g, rfl⟩ := Polynomial.map_surjective j hj f
      exact ⟨g, fun σ => by rw [Φ.apply_symm_apply, hf, key]⟩
    choose t ht using this
    refine ⟨t, ?_⟩
    have : incl C h t = Φ.symm w := funext ht
    rw [this, Φ.apply_symm_apply]
  · rintro ⟨t, rfl⟩ i
    obtain ⟨f, hf⟩ := (hΦ (incl C h t)).1 (fun i => ⟨t i, rfl⟩) i
    exact ⟨f.map j, fun σ => by rw [hf, key]⟩
end GlobalTheory.FrameModel
