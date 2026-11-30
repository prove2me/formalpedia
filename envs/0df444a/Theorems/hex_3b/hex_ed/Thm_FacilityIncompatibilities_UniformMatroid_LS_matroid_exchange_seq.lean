-- Prove2me | Theorems.hex_3b.hex_ed.Thm_FacilityIncompatibilities_UniformMatroid_LS_matroid_exchange_seq
-- name    : FacilityIncompatibilities.UniformMatroid.LS.matroid_exchange_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:51:46.607942+00:00
-- url     : https://prove2.me/theorems/3bedac50-234c-4e64-ba7f-8f4b33b26ace
-- title:
--   Exchange sequences in a matroid (Schrijver, Lemma 39.13)
-- statement:
--   Let $M$ be a matroid on a type $\alpha$ (ground set everything), $I$ an independent finite set, and $(y_s,z_s)_{s<k}$ pairs with distinct $y_s\in I$ and distinct $z_s\notin I$ such that
--
--   1. $I-y_s+z_s$ is independent for every $s<k$;
--   2. $I-y_s+z_t$ is dependent whenever $s<t<k$.
--
--   Then
--   $$I' = \big(I\setminus\{y_0,\dots,y_{k-1}\}\big)\cup\{z_0,\dots,z_{k-1}\}$$
--   is independent. If moreover every $I+z_s$ is dependent, then $\operatorname{cl}(I')=\operatorname{cl}(I)$.
--
--   This is the exchange lemma behind augmenting-path algorithms for matroid intersection; it shows that augmentations along shortest paths of the exchange graph keep the fibres of the evaluation algorithm independent.
-- source:
--   Schrijver, Combinatorial Optimization (2003), Lemma 39.13; used for the augmentations of the evaluation algorithm

import Mathlib
set_option autoImplicit false

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem matroid_exchange_seq {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (I : Finset α) (hI : M.Indep (I : Set α)) (k : ℕ) (y z : ℕ → α)
    (hy : ∀ s < k, y s ∈ I) (hz : ∀ s < k, z s ∉ I)
    (hyinj : ∀ s < k, ∀ t < k, y s = y t → s = t) (hzinj : ∀ s < k, ∀ t < k, z s = z t → s = t)
    (h1 : ∀ s < k, M.Indep (↑(insert (z s) (I.erase (y s))) : Set α))
    (h2 : ∀ s t, s < t → t < k → ¬ M.Indep (↑(insert (z t) (I.erase (y s))) : Set α)) :
    M.Indep (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) ∧
    ((∀ s < k, ¬ M.Indep (↑(insert (z s) I) : Set α)) →
      M.closure (↑((I \ (Finset.range k).image y) ∪ (Finset.range k).image z) : Set α) =
        M.closure (I : Set α)) := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
