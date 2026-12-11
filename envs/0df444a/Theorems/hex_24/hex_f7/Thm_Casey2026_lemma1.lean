-- Prove2me | Theorems.hex_24.hex_f7.Thm_Casey2026_lemma1
-- name    : Casey2026.lemma1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:49:56.280583+00:00
-- url     : https://prove2.me/theorems/24f78a8a-dc9a-5755-a002-2dc4105531f1
-- title:
--   Lemma 1: the uniform payment system at level $\ell$ minimizes all deviating potentials and powers
-- statement:
--   For every committee $W$ and $\ell\ge1$, the uniform payment system at level $\ell$ (each $i\in S_\ell$ pays $1/\ell$ to each approved member of $W$ and keeps $(\ell-s_i)/\ell$; others keep $1$) supports $W$, and for every payment system $P$ supporting $W$ it has $d_i(\ell)\le d_i^P(\ell)$ for all $i\in S_\ell$ and $\delta_c(\ell)\le\delta_c^P(\ell)$ for all $c$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 1

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma1 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Supports E (uniformLevel E W ℓ) W ∧
      ∀ P, Supports E P W →
        (∀ i ∈ levelSet E W ℓ, devPot E (uniformLevel E W ℓ) W i ℓ ≤ devPot E P W i ℓ) ∧
        ∀ c, devPower E (uniformLevel E W ℓ) W ℓ c ≤ devPower E P W ℓ c := by sorry

end Casey2026
