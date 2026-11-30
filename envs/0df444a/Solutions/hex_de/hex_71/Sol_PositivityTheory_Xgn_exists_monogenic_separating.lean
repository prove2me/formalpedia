-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_monogenic_separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:04.434131+00:00
-- url     : https://prove2.me/submissions/1cc83207-dbac-40ce-a74e-42a832f91f57

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
import Theorems.hex_c3.hex_03.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_poly
import Theorems.hex_85.hex_77.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [CharZero C] [Algebra V C] [IsFractionRing V C] (emb : (E →+* C) → (𝓞 E →+* V)), (∀ s (a : 𝓞 E), algebraMap V C (emb s a) = s (a : E)) → Nat.card (E →+* C) = Module.finrank ℚ E → ∀ σ : E →+* C, ∃ π : 𝓞 E, (∀ s s' : E →+* C, (∀ a, ¬ IsUnit (emb s a - emb σ a)) → (∀ a, ¬ IsUnit (emb s' a - emb σ a)) → emb s π = emb s' π → s = s') ∧ ∀ f : (E →+* C) → V, (∀ s, (∃ a, IsUnit (emb s a - emb σ a)) → f s = 0) → ((∃ g : Polynomial V, ∀ s, (∀ a, ¬ IsUnit (emb s a - emb σ a)) → f s = g.eval (emb s π)) ↔ f ∈ Submodule.span V (Set.range fun a : 𝓞 E => fun s => emb s a)) := by
  intro E _ _ V C _ _ _ _ _ _ _ emb hemb hcard σ
  classical
  haveI : IsLocalRing V := ValuationRing.isLocalRing V
  haveI : Finite (E →+* C) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact (Module.finrank_pos (R := ℚ) (M := E)).ne')
  letI : Fintype (E →+* C) := Fintype.ofFinite _
  obtain ⟨π, hπ⟩ := PositivityTheory.Xgn.MonogenicSeparating.ex_poly E V
    {s : E →+* C // ∀ a, ¬ IsUnit (emb s a - emb σ a)} (fun s => emb s.1) (emb σ)
    (fun s a => s.2 a)
  refine ⟨π, ?_, ?_⟩
  · intro s s' hs hs' heq
    have hagree : ∀ a : 𝓞 E, s (a : E) = s' (a : E) := by
      intro a
      obtain ⟨g, hg⟩ := hπ a
      have h₁ := hg ⟨s, hs⟩
      have h₂ := hg ⟨s', hs'⟩
      simp only at h₁ h₂
      rw [← hemb, ← hemb, h₁, h₂, heq]
    exact IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun a => hagree a)
  · intro f hf
    have hTspan : ∀ x ∈ Algebra.adjoin V (Set.range fun a : 𝓞 E => fun s => emb s a),
        x ∈ Submodule.span V (Set.range fun a : 𝓞 E => fun s => emb s a) := by
      intro x hx
      have hx' : x ∈ Subalgebra.toSubmodule
          (Algebra.adjoin V (Set.range fun a : 𝓞 E => fun s => emb s a)) := hx
      rw [Algebra.adjoin_eq_span] at hx'
      have hcl : ∀ y ∈ Submonoid.closure (Set.range fun a : 𝓞 E => fun s => emb s a),
          y ∈ Set.range fun a : 𝓞 E => fun s => emb s a := by
        intro y hy
        induction hy using Submonoid.closure_induction with
        | mem z hz => exact hz
        | one => exact ⟨1, funext fun s => map_one (emb s)⟩
        | mul z w _ _ hz hw =>
          obtain ⟨a, rfl⟩ := hz
          obtain ⟨b, rfl⟩ := hw
          exact ⟨a * b, funext fun s => map_mul (emb s) a b⟩
      exact Submodule.span_mono (fun y hy => hcl y hy) hx'
    have haeval : ∀ (g : Polynomial V) (s : E →+* C),
        (Polynomial.aeval (fun s => emb s π) g) s = g.eval (emb s π) := by
      intro g s
      have h := Polynomial.aeval_algHom_apply (Pi.evalAlgHom V (fun _ : E →+* C => V) s)
        (fun s => emb s π) g
      simp only [Pi.evalAlgHom_apply, Polynomial.coe_aeval_eq_eval] at h
      exact h.symm
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨u, huT, hu1, hu0⟩ := PositivityTheory.Xgn.MonogenicSeparating.ex_idem emb σ
        (Algebra.adjoin V (Set.range fun a : 𝓞 E => fun s => emb s a))
        (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
      have hxπ : (fun s => emb s π) ∈
          Algebra.adjoin V (Set.range fun a : 𝓞 E => fun s => emb s a) :=
        Algebra.subset_adjoin ⟨π, rfl⟩
      have hgT : Polynomial.aeval (fun s => emb s π) g ∈
          Algebra.adjoin V (Set.range fun a : 𝓞 E => fun s => emb s a) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hxπ)
          (Polynomial.aeval_mem_adjoin_singleton V _)
      have hfu : f = u * Polynomial.aeval (fun s => emb s π) g := by
        funext s
        rw [Pi.mul_apply]
        by_cases hs : ∀ a, ¬ IsUnit (emb s a - emb σ a)
        · rw [hu1 s hs, one_mul, hg s hs, haeval]
        · push_neg at hs
          rw [hu0 s hs, zero_mul, hf s hs]
      rw [hfu]
      exact hTspan _ (Subalgebra.mul_mem _ huT hgT)
    · intro hfspan
      have key : ∀ x (hx : x ∈ Submodule.span V (Set.range fun a : 𝓞 E => fun s => emb s a)),
          ∃ g : Polynomial V, ∀ s, (∀ a, ¬ IsUnit (emb s a - emb σ a)) →
            x s = g.eval (emb s π) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨g, hg⟩ := hπ a
          exact ⟨g, fun s hs => hg ⟨s, hs⟩⟩
        | zero => exact ⟨0, fun s _ => by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨g₁, h₁⟩ := hx
          obtain ⟨g₂, h₂⟩ := hy
          exact ⟨g₁ + g₂, fun s hs => by rw [Pi.add_apply, h₁ s hs, h₂ s hs, Polynomial.eval_add]⟩
        | smul r x _ hx =>
          obtain ⟨g, hg⟩ := hx
          exact ⟨r • g, fun s hs => by rw [Pi.smul_apply, hg s hs, Polynomial.eval_smul]⟩
      exact key f hfspan
end PositivityTheory.Xgn
