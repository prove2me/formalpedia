-- Prove2me | solution 1 for ProperEqExtensive.PPE.potential_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:52.547667+00:00
-- url     : https://prove2.me/submissions/28b1e5b9-71e0-48fe-a187-6670954e7ed5

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_unique' (Γ : EFG) (Φ Ψ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (hΨ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Ψ (Function.update s i a) - Ψ s) :
    ∃ c : ℝ, ∀ s, Φ s = Ψ s + c := by
  by_cases hne : Nonempty (∀ i, ↥((Γ.T i).pure))
  · obtain ⟨s0⟩ := hne
    refine ⟨Φ s0 - Ψ s0, fun t => ?_⟩
    have step : ∀ (r : ∀ i, ↥((Γ.T i).pure)) (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
        Φ (Function.update r i a) - Ψ (Function.update r i a) = Φ r - Ψ r := by
      intro r i a
      have h1 := hΦ i r a
      have h2 := hΨ i r a
      linarith
    let rr : Finset (Fin Γ.n) → ∀ i, ↥((Γ.T i).pure) := fun A i => if i ∈ A then t i else s0 i
    have key : ∀ A : Finset (Fin Γ.n), Φ (rr A) - Ψ (rr A) = Φ s0 - Ψ s0 := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [rr]
      | insert a A ha ih =>
        have hr : rr (insert a A) = Function.update (rr A) a (t a) := by
          funext i
          by_cases hi : i = a
          · subst hi; simp [rr]
          · simp [rr, hi]
        rw [hr, step, ih]
    have hfull : rr Finset.univ = t := by funext i; simp [rr]
    have := key Finset.univ
    rw [hfull] at this
    linarith
  · exact ⟨0, fun s => absurd ⟨s⟩ hne⟩

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (Φ Ψ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (hΨ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Ψ (Function.update s i a) - Ψ s) :
    ∃ c : ℝ, ∀ s, Φ s = Ψ s + c :=
  ProperEqExtensive.PPE.potential_unique' Γ Φ Ψ hΦ hΨ
