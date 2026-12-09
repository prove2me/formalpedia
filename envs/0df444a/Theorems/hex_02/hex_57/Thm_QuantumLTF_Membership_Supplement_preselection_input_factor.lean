-- Prove2me | Theorems.hex_02.hex_57.Thm_QuantumLTF_Membership_Supplement_preselection_input_factor
-- name    : QuantumLTF.Membership.Supplement.preselection_input_factor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:48.922949+00:00
-- url     : https://prove2.me/theorems/0257d7fe-70e8-5c32-8dce-61de288e2a90
-- title:
--   Exact preselection product with unused direction copies
-- statement:
--   The input product of direction states and the zero extra registers factors exactly into the selector input, the dormant copies, and the zero conditions on the remaining wires.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_d4.hex_79.Def_QuantumLTF_Membership_Supplement_dirAmp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Theorems.hex_ba.hex_64.Thm_QuantumLTF_Membership_Supplement_active_direction_amplitude_factor
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement HKOT23

open Classical in
theorem QuantumLTF.Membership.Supplement.preselection_input_factor {n a b m k extra : ℕ} (P : PureTomography b m)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) (hn : n ≤ 2^b) :
    let s := a+b
    let N := (m+k)*s
    let high (j : Fin m) (i : Fin a) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(i.castAdd b))).castAdd extra
    let low (j : Fin m) (i : Fin b) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),Fin.natAdd a i)).castAdd extra
    let seed (i : Fin P.seedBits) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      (i.castAdd (m*b)).castAdd P.selectionAncillas
    let sample (j : Fin m) (i : Fin b) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      (Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas
    let work (i : Fin P.selectionAncillas) : Fin (P.seedBits+m*b+P.selectionAncillas) :=
      Fin.natAdd (P.seedBits+m*b) i
    ∀ (sel : Fin (P.seedBits+m*b+P.selectionAncillas) ↪ Fin (N+extra))
      (dorm : Fin (k*s) ↪ Fin (N+extra)),
    (∀ j i, sel (sample j i) = low j i) →
    (∀ i, N ≤ (sel (seed i)).val) →
    (∀ i, N ≤ (sel (work i)).val) →
    (∀ j i, high j i ∉ Set.range sel ∧ high j i ∉ Set.range dorm) →
    (∀ i, (dorm i).val < N) →
    (∀ j : Fin k, ∀ i : Fin s, dorm (finProdFinEquiv (j,i)) =
      (finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra) →
    (∀ i : Fin (N+extra), i.val < N →
      (∃ j h, i = high j h) ∨ (∃ j l, i = low j l) ∨ i ∈ Set.range dorm) →
    let u : EuclideanSpace ℂ (Qubits b) := WithLp.toLp 2 (dirAmp b w)
    let localInput : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
      WithLp.toLp 2 fun z =>
        if (∀ i, z (seed i) = false) ∧ (∀ i, z (work i)=false) then
          ∏ j : Fin m, u (fun i => z (sample j i)) else 0
    ∀ y : Qubits (N+extra),
      (if ∀ i : Fin extra, y (Fin.natAdd N i)=false then
        ∏ j : Fin (m+k), dirAmp s w (splitReg (m+k) s (y ∘ Fin.castAdd extra) j)
        else 0) =
      if ∀ i, i ∉ Set.range sel → i ∉ Set.range dorm → y i = false then
        localInput (y ∘ sel) * (∏ j : Fin k, dirAmp s w (splitReg k s (y ∘ dorm) j)) else 0 := by sorry
