-- Prove2me | solution 1 for AgnosticTNS.Aux.PRD.product_states
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:00:02.844873+00:00
-- url     : https://prove2.me/submissions/9d47b6f1-6c08-4a45-b05e-fbc17737867a

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

open AgnosticTNS

namespace AgnosticTNS.Aux.PRDpf

theorem tns_ones {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    (hw : ∀ e, w e = 1) :
    TNS d G w = {ψ | (∃ f : Fin n → Fin d → ℂ, ψ = fun i => ∏ v, f v (i v)) ∧
      ∑ x, ‖ψ x‖ ^ 2 = 1} := by
  classical
  have hlt : ∀ e, 0 < w e := fun e => by rw [hw e]; exact Nat.one_pos
  let j0 : (e : G.edgeSet) → Fin (w e) := fun e => ⟨0, hlt e⟩
  have hall : ∀ j : (e : G.edgeSet) → Fin (w e), j = j0 := by
    intro j; funext e; apply Fin.ext
    have h1 : (j e).val < 1 := (hw e) ▸ (j e).2
    show (j e).val = 0; omega
  have hsum : ∀ (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) (i : Fin n → Fin d),
      tnState G w φ i = ∏ v, φ v (i v) (fun e => j0 ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
    intro φ i
    unfold tnState
    rw [Fintype.sum_eq_single j0 (fun j hj => absurd (hall j) hj)]
  ext ψ
  constructor
  · rintro ⟨⟨φ, rfl⟩, hn⟩
    refine ⟨⟨fun v a => φ v a (fun e => j0 ⟨e.1, G.incidenceSet_subset v e.2⟩), ?_⟩, hn⟩
    funext i; exact hsum φ i
  · rintro ⟨⟨f, rfl⟩, hn⟩
    refine ⟨⟨fun v a _ => f v a, ?_⟩, hn⟩
    funext i; rw [hsum]

end AgnosticTNS.Aux.PRDpf

open AgnosticTNS AgnosticTNS.Aux.PRDpf in
theorem solution {n : ℕ} (d χ : ℕ) :
    (∀ (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ), (∀ e, w e = 1) →
      TNS d G w = {ψ | (∃ f : Fin n → Fin d → ℂ, ψ = fun i => ∏ v, f v (i v)) ∧
        ∑ x, ‖ψ x‖ ^ 2 = 1}) ∧
    TNSchi d (⊥ : SimpleGraph (Fin n)) χ =
      {ψ | (∃ f : Fin n → Fin d → ℂ, ψ = fun i => ∏ v, f v (i v)) ∧ ∑ x, ‖ψ x‖ ^ 2 = 1} := by
  refine ⟨fun G w hw => tns_ones d G w hw, ?_⟩
  have hE : ∀ e : (⊥ : SimpleGraph (Fin n)).edgeSet, False := fun e => by
    obtain ⟨e, he⟩ := e; simp at he
  let w0 : (⊥ : SimpleGraph (Fin n)).edgeSet → ℕ := fun _ => 1
  rw [← tns_ones d ⊥ w0 (fun _ => rfl)]
  ext ψ
  constructor
  · intro hψ
    obtain ⟨w, -, hψ⟩ := Set.mem_iUnion₂.1 hψ
    have : w = w0 := funext fun e => (hE e).elim
    subst this; exact hψ
  · intro hψ
    exact Set.mem_iUnion₂.2 ⟨w0, fun e => (hE e).elim, hψ⟩
