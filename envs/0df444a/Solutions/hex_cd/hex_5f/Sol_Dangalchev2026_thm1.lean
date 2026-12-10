-- Prove2me | solution 1 for Dangalchev2026.thm1
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:24.299939+00:00
-- url     : https://prove2.me/submissions/8cf10012-c988-470c-aa39-abb4c4fb4f72

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Dangalchev2026 SimpleGraph in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    closeness (G □ (⊤ : SimpleGraph (Fin 2))) = 3 * closeness G + Fintype.card V := by
  have hw : ∀ d : ℕ∞, weight (d + 1) = weight d / 2 := by
    intro d
    induction d using ENat.recTopCoe with
    | top => simp [weight]
    | coe n =>
      have : ((n : ℕ∞) + 1) = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      rw [this]
      simp only [weight, ENat.natCast_ne_top, if_false, ENat.toNat_natCast, pow_succ]
      ring
  have hC : ∀ {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      closeness H = ∑ i, ∑ j, weight (H.edist i j) - Fintype.card W := by
    intro W _ _ H
    simp only [closeness]
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, weight (H.edist i j) =
        ∑ j, weight (H.edist i j) - 1 := fun i => by
      have := Finset.sum_erase_add Finset.univ (fun j => weight (H.edist i j)) (Finset.mem_univ i)
      have hi : weight (H.edist i i) = 1 := by simp [weight]
      simp only [hi] at this
      linarith
    simp [this, Finset.sum_sub_distrib]
  rw [hC, hC, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, SimpleGraph.edist_boxProd]
  have e : ∀ s t : Fin 2, (⊤ : SimpleGraph (Fin 2)).edist s t = if s = t then 0 else 1 := by
    intro s t
    split_ifs with h
    · simp [h]
    · exact SimpleGraph.edist_eq_one_iff_adj.2 (by simpa using h)
  simp only [e, Fin.sum_univ_two, Finset.sum_add_distrib]
  simp [hw, ← Finset.sum_div]
  ring
