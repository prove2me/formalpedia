-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.th_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:55:58.878134+00:00
-- url     : https://prove2.me/submissions/db5eb3bc-fe6e-4026-9624-65d6af3c6c07

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
  [AddCommGroup W] {A : Subalgebra R (T → R)} {L : Type} [AddCommGroup L] [Module R L] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution {C : Type} [AddCommGroup C] [Module R C] (toN : W → T) (fromN : T → W) (h1 : fromN 1 = 0) (h0 : toN 0 = 1)
    (hft : ∀ a, fromN (toN a) = a) (hst : ∀ f ∈ A, (fun t => f (toN (fromN t))) ∈ A)
    (M : AddSubgroup (W → Ω)) (hM : ∀ g, g ∈ M ↔ ∃ f ∈ A, ∀ a, ((f (toN a) : R) : Ω) = g a)
    (hMR : ∀ a ∈ R, ∀ g ∈ M, a • g ∈ M)
    (I : Submodule R (T → R)) (hI : ∀ f, f ∈ I ↔ f ∈ A ∧ f 1 = 0) (cl : I →ₗ[R] C)
    (θ : Module.Dual R L →ₗ[R] C) (hsurj : Function.Surjective θ)
    (Der : (T → R) → Module.Dual R L → Prop)
    (hDer : ∀ (f : I) (w : Module.Dual R L), θ w = cl f ↔ Der f.1 w)
    (N : ℕ) (hker : ∀ w, θ w = 0 ↔ ∃ u, w = N • u)
    (ev : Module.Dual R L →ₗ[R] (Fin r → Ω)) (Λ : AddSubgroup (Fin r → Ω))
    (H1 : ∀ u, ev u ∈ dotDual R Λ)
    (H2 : ∀ m ∈ dotDual R Λ, ∃ u, ev u = m ∧ ∃ f : I,
      (∀ t, f.1 (toN (fromN t)) = f.1 t) ∧ θ u = cl f)
    (Th : AddSubgroup ((W → Ω) × (Fin r → Ω)))
    (hTh : Th = AddSubgroup.closure {z | z.1 ∈ M ∧ z.1 0 = 0 ∧ ∃ (f : T → R) (u : Module.Dual R L),
      (∀ t, ((f t : R) : Ω) = z.1 (fromN t)) ∧ Der f u ∧ ∀ k, z.2 k = ev u k}) :
    (∀ a ∈ R, ∀ v ∈ Th, a • v ∈ Th) ∧ (∀ g, (∃ m, (g, m) ∈ Th) ↔ g ∈ M ∧ g 0 = 0) ∧
      (∀ m, (∃ g, (g, m) ∈ Th) ↔ m ∈ dotDual R Λ) ∧
      ∀ m, (0, m) ∈ Th ↔ m ∈ mulLat (N : Ω) (dotDual R Λ) := by
  have haug : ∀ g ∈ M, g 0 = 0 → ∃ f : I, ∀ t, ((f.1 t : R) : Ω) = g (fromN t) := by
    intro g hg hg0
    obtain ⟨f₀, hf₀, h⟩ := (hM g).1 hg
    have hz : (fun t => f₀ (toN (fromN t))) 1 = 0 := by
      apply Subtype.ext
      simp only [h1]
      simpa using (h 0).trans hg0
    exact ⟨⟨_, (hI _).2 ⟨hst f₀ hf₀, hz⟩⟩, fun t => h _⟩
  let S : ((W → Ω) × (Fin r → Ω)) → Prop := fun z => z.1 ∈ M ∧ z.1 0 = 0 ∧ ∃ (f : I)
    (u : Module.Dual R L), (∀ t, ((f.1 t : R) : Ω) = z.1 (fromN t)) ∧ θ u = cl f ∧ z.2 = ev u
  have hSTh : ∀ z, S z → z ∈ Th := by
    rintro z ⟨hz, hz0, f, u, hf, hu, hev⟩
    rw [hTh]
    exact AddSubgroup.subset_closure ⟨hz, hz0, f.1, u, hf, (hDer f u).1 hu, fun k => by rw [hev]⟩
  have hThS : ∀ z ∈ Th, S z := by
    intro z hz
    rw [hTh] at hz
    induction hz using AddSubgroup.closure_induction with
    | mem z h =>
      obtain ⟨hz, hz0, f, u, hf, hd, hev⟩ := h
      obtain ⟨f', hf'⟩ := haug _ hz hz0
      have hff : f'.1 = f := funext fun t => Subtype.ext ((hf' t).trans (hf t).symm)
      refine ⟨hz, hz0, f', u, hf', (hDer f' u).2 (hff ▸ hd), funext hev⟩
    | zero =>
      exact ⟨M.zero_mem, rfl, 0, 0, fun t => rfl, by simp, by simp⟩
    | add z z' _ _ h h' =>
      obtain ⟨hz, hz0, f, u, hf, hu, hev⟩ := h
      obtain ⟨hz', hz0', f', u', hf', hu', hev'⟩ := h'
      refine ⟨M.add_mem hz hz', by simp [hz0, hz0'], f + f', u + u', fun t => ?_, ?_, ?_⟩
      · have h3 := hf t
        have h4 := hf' t
        simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Subalgebra.coe_add, h3, h4]
      · rw [map_add, map_add, hu, hu']
      · simp [hev, hev']
    | neg z _ h =>
      obtain ⟨hz, hz0, f, u, hf, hu, hev⟩ := h
      refine ⟨M.neg_mem hz, by simp [hz0], -f, -u, fun t => ?_, ?_, ?_⟩
      · have h3 := hf t
        simp only [Submodule.coe_neg, Pi.neg_apply, Prod.fst_neg, Subalgebra.coe_neg, h3]
      · rw [map_neg, map_neg, hu]
      · simp [hev]
  refine ⟨fun a ha v hv => ?_, fun g => ⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨hz, hz0, f, u, hf, hu, hev⟩ := hThS v hv
    let a' : R := ⟨a, ha⟩
    refine hSTh _ ⟨hMR a ha _ hz, by simp [hz0], a' • f, a' • u, fun t => ?_, ?_, ?_⟩
    · have h3 := hf t
      change a * ((f.1 t : R) : Ω) = a * v.1 (fromN t)
      rw [h3]
    · rw [map_smul, hu, map_smul]
    · simp only [Prod.smul_snd, hev, map_smul]
      rfl
  · rintro ⟨m, hm⟩
    obtain ⟨hz, hz0, -⟩ := hThS _ hm
    exact ⟨hz, hz0⟩
  · rintro ⟨hg, hg0⟩
    obtain ⟨f, hf⟩ := haug g hg hg0
    obtain ⟨u, hu⟩ := hsurj (cl f)
    exact ⟨ev u, hSTh _ ⟨hg, hg0, f, u, hf, hu, rfl⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨-, -, f, u, -, -, hev⟩ := hThS _ hg
    change m = _ at hev
    rw [hev]
    exact H1 u
  · intro hm
    obtain ⟨u, hu, f, hf, hθ⟩ := H2 m hm
    have hfI := (hI _).1 f.2
    refine ⟨fun a => ((f.1 (toN a) : R) : Ω), hSTh _ ⟨(hM _).2 ⟨_, hfI.1, fun a => rfl⟩, ?_, f, u,
      fun t => ?_, hθ, hu.symm⟩⟩
    · simp [h0, hfI.2]
    · simp [hf]
  · intro hm
    obtain ⟨-, -, f, u, hf, hu, hev⟩ := hThS _ hm
    have hf0 : f = 0 := by
      apply Subtype.ext
      ext t
      simpa using hf t
    rw [hf0, map_zero] at hu
    obtain ⟨u', rfl⟩ := (hker u).1 hu
    refine ⟨ev u', H1 u', ?_⟩
    change (N : Ω) • ev u' = m
    rw [show m = ev (N • u') from hev, map_nsmul, Nat.cast_smul_eq_nsmul]
  · rintro ⟨m', hm', rfl⟩
    obtain ⟨u', hu', -⟩ := H2 m' hm'
    refine hSTh _ ⟨M.zero_mem, rfl, 0, N • u', fun t => rfl, ?_, ?_⟩
    · rw [map_zero]
      exact (hker _).2 ⟨u', rfl⟩
    · change (N : Ω) • m' = _
      rw [map_nsmul, hu', Nat.cast_smul_eq_nsmul]
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
