-- Prove2me | solution 1 for HKOT23.FiniteSampler.compose_seeded_physical_circuits
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:27:00.597573+00:00
-- url     : https://prove2.me/submissions/9bf1b889-f3af-4122-83e9-f58665c685ea

import Mathlib
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Theorems.hex_9f.hex_1c.Thm_HKOT23_FiniteSampler_coherent_seeded_product_clean

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

open Classical in
theorem solution (s b a : ℕ)
    (l : List ((Qubits s → Matrix (Qubits b) (Qubits b) ℂ) × Circuit gates12 (s+b+a)))
    (h : ∀ T ∈ l, ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
      T.2.unitary (Fin.append (Fin.append r' y) z)
        (Fin.append (Fin.append r x) (fun _ => false)) =
        if r'=r ∧ z=(fun _ => false) then T.1 r y x else 0) :
    ∃ C : Circuit gates12 (s+b+a),
      C.size = (l.map (fun T => T.2.size)).sum ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
        C.unitary (Fin.append (Fin.append r' y) z)
          (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ z=(fun _ => false)
          then ((l.map (fun (T : (Qubits s → Matrix (Qubits b) (Qubits b) ℂ) × Circuit gates12 (s+b+a)) => T.1 r)).reverse.prod) y x else 0 := by
  classical
  letI : DecidableEq (Qubits s) := Classical.decEq _
  letI : DecidableEq (Qubits b) := Classical.decEq _
  letI : DecidableEq (Qubits a) := Classical.decEq _
  let e : (Qubits s × Qubits b) × Qubits a ≃ Qubits (s+b+a) :=
    ((Fin.appendEquiv s b).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv (s+b) a)
  let f := Matrix.reindexRingEquiv ℂ e.symm
  let L : List ((Qubits s → Matrix (Qubits b) (Qubits b) ℂ) ×
      Matrix ((Qubits s × Qubits b) × Qubits a) ((Qubits s × Qubits b) × Qubits a) ℂ) :=
    l.map (fun T => (T.1,f T.2.unitary))
  let C : Circuit gates12 (s+b+a) := (l.map Prod.snd).flatten
  have Csize : C.size = (l.map (fun T => T.2.size)).sum := by
    simp [C,Circuit.size,List.length_flatten,List.map_map,Function.comp_def]
  have hC (l₀ : List ((Qubits s → Matrix (Qubits b) (Qubits b) ℂ) × Circuit gates12 (s+b+a))) :
      f (Circuit.unitary (l₀.map Prod.snd).flatten) = (l₀.map (fun T => f T.2.unitary)).reverse.prod := by
    induction l₀ with
    | nil => simp [Circuit.unitary,map_one]
    | cons T l₀ ih =>
      have H : Circuit.unitary (List.map Prod.snd (T::l₀)).flatten =
          Circuit.unitary (l₀.map Prod.snd).flatten * T.2.unitary := by
        simp [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
      rw [H,map_mul,ih]
      simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
  have hU : f C.unitary = (L.map Prod.snd).reverse.prod := by
    simpa only [C,L,List.map_map,Function.comp_def] using hC l
  have hL : ∀ T ∈ L, ∀ r r' x y z,
      T.2 ((r',y),z) ((r,x),fun _ => false) =
        if r'=r ∧ z=(fun _ => false) then T.1 r y x else 0 := by
    intro T ht r r' x y z
    obtain ⟨O,hO,rfl⟩ := List.mem_map.mp ht
    change O.2.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) = _
    have H := h O hO r r' x y z
    by_cases E : r'=r ∧ z=(fun _ => false)
    · simpa only [if_pos E] using H
    · simpa only [if_neg E] using H
  refine ⟨C,Csize,?_⟩
  intro r r' x y z
  have H := HKOT23.FiniteSampler.coherent_seeded_product_clean (fun _ : Fin a => false) L
    (by
      intro T hT r r' x y z
      by_cases E : r'=r ∧ z=(fun _ => false)
      · simpa only [if_pos E] using hL T hT r r' x y z
      · simpa only [if_neg E] using hL T hT r r' x y z) r r' x y z
  rw [← hU] at H
  have ELeft : f C.unitary ((r',y),z) ((r,x),fun _ => false) =
    C.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) := rfl
  rw [ELeft] at H
  have EDec : (fun u v : Qubits b => Classical.propDecidable (u=v)) =
      (fun u v : Qubits b => Fintype.decidablePiFintype u v) := Subsingleton.elim _ _
  by_cases E : r'=r ∧ z=(fun _ => false)
  · simp only [if_pos E,L,List.map_map,Function.comp_def] at H ⊢
    refine H.trans ?_
    let F (d : DecidableEq (Qubits b)) := @List.prod (Matrix (Qubits b) (Qubits b) ℂ) _ (@Matrix.one (Qubits b) ℂ d _ _) (l.map (fun T => T.1 r)).reverse y x
    exact congrArg F EDec
  · simpa only [if_neg E] using H
