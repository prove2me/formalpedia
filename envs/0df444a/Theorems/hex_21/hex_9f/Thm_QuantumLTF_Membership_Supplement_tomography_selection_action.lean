-- Prove2me | Theorems.hex_21.hex_9f.Thm_QuantumLTF_Membership_Supplement_tomography_selection_action
-- name    : QuantumLTF.Membership.Supplement.tomography_selection_action
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:43:32.14515+00:00
-- url     : https://prove2.me/theorems/219f95ab-219b-5fef-b188-2e9c20b0784f
-- title:
--   Coherent finite tomography selection on tensor copies
-- statement:
--   Prepare a seed register with the same amplitude on every seed, a data register containing tensor copies of the input, and zero workspace. A finite tomography selection circuit with the stipulated clean basis-selection semantics preserves the seed and clears the workspace. Its output amplitude at each seed and family of sample outcomes is the seed amplitude times the product of the selected single-copy output amplitudes.
-- source:
--   Circuit semantics for the finite tomography stage of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6. Uses the coherent basis-selection certificate of the HKOT23 PureTomography interface.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

open QAlgorithms QuantumLTF.Membership Matrix
set_option autoImplicit false

open Classical in
theorem QuantumLTF.Membership.Supplement.tomography_selection_action
    {b m : ℕ} (P : HKOT23.PureTomography b m) (hP : P.HasSelectionSemantics)
    (u : EuclideanSpace ℂ (Qubits b)) (c : ℂ)
    (r : Qubits P.seedBits) (y : Fin m → Qubits b) (a : Qubits P.selectionAncillas) :
    let ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
      WithLp.toLp 2 fun z =>
        if ∀ i : Fin P.selectionAncillas, z (Fin.natAdd (P.seedBits+m*b) i) = false then
          c * ∏ j : Fin m, u (fun i : Fin b =>
            z ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas))
        else 0
    act P.selection.unitary ψ
      (Fin.append (Fin.append r (HKOT23.PureTomography.flatSamples y)) a) =
      if a = (fun _ => false) then c * ∏ j, act (P.basisCircuit r j).unitary u (y j) else 0 := by sorry
