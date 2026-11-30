-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.lemma_three_a_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:51:31.244881+00:00
-- url     : https://prove2.me/submissions/c26da198-f49e-4c52-983f-c30186adbe13

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_cc.hex_fb.Thm_Formalism_RepresentationBoundsCohomology_N1_lemma_three_psi_operator
import Theorems.hex_26.hex_52.Thm_Formalism_RepresentationBoundsCohomology_N1_lemma_three_key_inclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : Lemma3a := by
  intro O A _ _ _ S ι pr D₁ D₂ _ _ _ _ _ _ _ _ W₁ W₂ F M h H c hU hP1 hP2 hH hc
  let aa : ι → Ideal A := fun i =>
    { carrier := {a | F.Kills i a}
      add_mem' := by
        intro a b ha hb n hn
        obtain ⟨x, hx, hfx⟩ := ha n hn
        obtain ⟨y, hy, hfy⟩ := hb n hn
        exact ⟨x + y, (W₁.N i).add_mem hx hy, by rw [map_add, hfx, hfy, add_smul]⟩
      zero_mem' := fun n _ => ⟨0, (W₁.N i).zero_mem, by simp⟩
      smul_mem' := by
        intro r a ha n hn
        obtain ⟨x, hx, hfx⟩ := ha n hn
        exact ⟨r • x, (W₁.N i).smul_mem r hx, by rw [map_smul, hfx, smul_smul, smul_eq_mul]⟩ }
  have key : ∀ i, ∀ a ∈ aa i, S.Q ^ H * a ∈ Ideal.map (S.φ : A →+* A) (aa (pr i)) := by
    intro i a ha
    have h0 := lemma_three_key_inclusion O A S D₂ D₂ (W₂.φ i).toAddMonoidHom (W₂.N (pr i))
      ((W₁.N (pr i)).map (F.f (pr i))) (W₂.N i) ((W₁.N i).map (F.f i)) (M i) (h i) (aa (pr i)) a hU
      (W₂.φ_smul i)
      (fun m _ hm => by
        have := (W₂.etale i).1 (a₁ := m) (a₂ := 0) (by simpa using hm)
        intro j
        rw [this]; rfl)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact F.N_le _ x hx)
      (fun b => Iff.rfl)
      (hP2.1 i)
      (by
        rintro _ ⟨x, hx, rfl⟩
        have hle : (Submodule.span A (W₁.φ i '' (W₁.N (pr i) : Set D₁))).map (F.f i) ≤
            Submodule.span A ((W₂.φ i).toAddMonoidHom ''
              (((W₁.N (pr i)).map (F.f (pr i)) : Submodule A D₂) : Set D₂)) := by
          rw [Submodule.map_span]
          apply Submodule.span_mono
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨F.f (pr i) x, ⟨x, hx, rfl⟩, (F.φ_comm i x).symm⟩
        rw [← map_smul]
        exact hle ⟨_, hP1.2 i x hx, rfl⟩)
      (fun n hn => ha n hn)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hH i)
    rw [hk, pow_add, mul_comm (S.Q ^ (M i + h i)), mul_assoc]
    exact Ideal.mul_mem_left _ _ h0
  have : Fact S.ℓ.Prime := ⟨S.hℓ⟩
  exact lemma_three_psi_operator S.ℓ A (S.φ : A →+* A) S.ε S.X S.Q H c ι pr aa pr.surjective S.φ_ε hU S.φ_X key
    (fun i => by
      have : S.ε - 1 = S.π := by simp [HidaSetting.ε]
      rw [this]
      exact hc i)
end Formalism.RepresentationBoundsCohomology.N1
