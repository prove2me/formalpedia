-- Prove2me | solution 1 for Formalism.IndefR.Mult.isAutFunSm_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T09:55:02.050506+00:00
-- url     : https://prove2.me/submissions/36f873b2-3b6a-41f8-ba27-e115146f1daf

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem solution : IsAutFunSm θ V (fun _ => 0) := by
  have hR : ∀ (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ),
      Rder θ V τ X (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro τ X; funext g; simp [Rder]
  have hfold : ∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ),
      l.foldr (fun p f => Rder θ V p.1 p.2 f) (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldr_cons, ih, hR]
  refine ⟨⟨fun _ _ _ => rfl, ⟨⊤, isOpen_univ, fun _ _ _ _ => rfl⟩, continuous_const⟩,
    fun _ _ _ _ _ => contDiff_const, ⟨⊥, inferInstance, Submodule.zero_mem _, fun τ k f hf => ?_⟩,
    ⟨0, fun l _ x => ⟨0, fun g _ => by rw [hfold]; simp⟩⟩⟩
  rw [Submodule.mem_bot] at hf ⊢
  subst hf
  have hRC : ∀ (X : Matrix (Fin V.rank) (Fin V.rank) ℂ), RderC θ V τ X 0 = 0 := by
    have hR0 : ∀ (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ), Rder θ V τ X 0 = 0 := hR
    intro X; funext g; simp [RderC, hR0]
  have hL : ∀ L : List ((GA D V → ℂ) → GA D V → ℂ), (∀ f ∈ L, f 0 = 0) →
      L.foldr (fun f acc => f acc) 0 = 0 := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons f L ih =>
      intro h; rw [List.foldr_cons, ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf'), h f List.mem_cons_self]
  simp only [gelf]
  exact Finset.sum_eq_zero fun c _ => hL _ (fun f hf => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact hRC _)

