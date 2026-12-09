-- Prove2me | Theorems.hex_40.hex_e8.Thm_QuantumLTF_Membership_Supplement_allocate_tomography_active_samples
-- name    : QuantumLTF.Membership.Supplement.allocate_tomography_active_samples
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:48:51.276474+00:00
-- url     : https://prove2.me/theorems/40e89d03-b0c0-512b-a6f4-eeb3ad0879f0
-- title:
--   Place active tomography registers on the low wires of a copy prefix
-- statement:
--   Use the low b wires of each of the first m of K input direction registers. Allocate the seed once and share it with both circuits, along with these active sample wires. Selection and decoder scratch are disjoint, and the canonical orientation register is disjoint from both. The seed, scratch, and canonical wires are all in the added workspace.
-- source:
--   Physical and arithmetic implementation of the finite tomography protocol in https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership

theorem QuantumLTF.Membership.Supplement.allocate_tomography_active_samples (K m s b high seed a p o : ℕ) (hm : m ≤ K) (hs : s = high+b) :
    let extra := seed+a+p+o
    ∃ (samples : Fin (m*b) ↪ Fin (K*s+extra))
      (selection : Fin (seed+m*b+a) ↪ Fin (K*s+extra))
      (post : Fin (seed+m*b+p) ↪ Fin (K*s+extra))
      (orient : Fin o ↪ Fin (K*s+extra)),
      (∀ j : Fin m, ∀ i : Fin b,
        samples (finProdFinEquiv (j,i)) =
          (finProdFinEquiv (Fin.castLE hm j, (Fin.natAdd high i).cast hs.symm)).castAdd extra) ∧
      (∀ i : Fin seed, selection ((i.castAdd (m*b)).castAdd a) =
        post ((i.castAdd (m*b)).castAdd p)) ∧
      (∀ i : Fin (m*b), selection ((Fin.natAdd seed i).castAdd a) = samples i ∧
        post ((Fin.natAdd seed i).castAdd p) = samples i) ∧
      (∀ i : Fin a, selection (Fin.natAdd (seed+m*b) i) ∉ Set.range post) ∧
      (∀ i, orient i ∉ Set.range selection ∧ orient i ∉ Set.range post) ∧
      (∀ i : Fin seed, K*s ≤ (selection ((i.castAdd (m*b)).castAdd a)).val) ∧
      (∀ i : Fin a, K*s ≤ (selection (Fin.natAdd (seed+m*b) i)).val) ∧
      (∀ i : Fin p, K*s ≤ (post (Fin.natAdd (seed+m*b) i)).val) ∧
      ∀ i, K*s ≤ (orient i).val := by sorry
