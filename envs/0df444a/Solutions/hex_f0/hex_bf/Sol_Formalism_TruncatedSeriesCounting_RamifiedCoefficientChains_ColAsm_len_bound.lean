-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:18:43.292142+00:00
-- url     : https://prove2.me/submissions/160aaea8-d401-4b98-8cfd-248cb5c3c0e8

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
import Theorems.hex_1a.hex_a3.Thm_Formalism_WachCohomologyFacts_PLenBound_length_le_of_span
import Theorems.hex_b7.hex_92.Thm_Formalism_WachCohomologyFacts_PLenBound_length_quot_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
theorem _root_.solution (a : O) (g e : ℕ) (Z Bc I : Submodule O M) (s : Finset M)
    (hcard : s.card ≤ g) (hZ : Submodule.span O (s : Set M) ⊔ Bc = Z) (hBc : Bc ≤ I)
    (hI : ∀ p ∈ Z, a ^ e • p ∈ I) :
    Module.length O (↥Z ⧸ I.comap Z.subtype) ≤
      (g : ℕ∞) * (e : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  classical
  have hsZ : ∀ x ∈ s, x ∈ Z := fun x hx => hZ ▸ Submodule.mem_sup_left (Submodule.subset_span hx)
  let v : s → (↥Z ⧸ I.comap Z.subtype) := fun x => Submodule.Quotient.mk ⟨x.1, hsZ x.1 x.2⟩
  have hkill : ∀ i, (a ^ e) • v i = 0 := by
    intro i
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hI i.1 (hsZ i.1 i.2)
  have hspan : Submodule.span O (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    let T : Submodule O M :=
      ((Submodule.span O (Set.range v)).comap (I.comap Z.subtype).mkQ).map Z.subtype
    have hT : Z ≤ T := by
      rw [← hZ]
      refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        intro y hy
        exact ⟨⟨y, hsZ y hy⟩, Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      · intro b hb
        have hbZ : b ∈ Z := hZ ▸ Submodule.mem_sup_right hb
        refine ⟨⟨b, hbZ⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using hBc hb)]
        exact Submodule.zero_mem _
    obtain ⟨z', hz', hzz⟩ := hT hz
    have hz'' : z' = ⟨z, hz⟩ := Subtype.ext hzz
    subst hz''
    exact hz'
  have h1 := length_le_of_span v (a ^ e) hspan hkill
  have h2 := length_quot_pow_le a e
  rw [Fintype.card_coe] at h1
  calc _ ≤ _ := h1
    _ ≤ (s.card : ℕ∞) * ((e : ℕ∞) * Module.length O (O ⧸ Ideal.span {a})) := by gcongr
    _ ≤ (g : ℕ∞) * ((e : ℕ∞) * Module.length O (O ⧸ Ideal.span {a})) := by
        gcongr
    _ = _ := (mul_assoc _ _ _).symm
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
