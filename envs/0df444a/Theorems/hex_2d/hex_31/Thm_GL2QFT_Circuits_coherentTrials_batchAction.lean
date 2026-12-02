-- Prove2me | Theorems.hex_2d.hex_31.Thm_GL2QFT_Circuits_coherentTrials_batchAction
-- name    : GL2QFT.Circuits.coherentTrials_batchAction
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T17:14:50.662784+00:00
-- url     : https://prove2.me/theorems/2d3136ab-6227-5832-8c85-b2dea7edbae4
-- title:
--   Exact action of the batch gate list on trial outputs and decoder inputs
-- statement:
--   Fix any concrete trial circuit, a register encoding of residue triples, and a reversible decoder with the promised basis action. For each native input string, the explicit batch gate list acts exactly as an isometric embedding of the tensor product of its $M$ local trial outputs. On valid triples the same embedding sends each basis tuple to a distinct physical basis string. Reading the first $W$ wires of this string gives the specified decoder applied to the ordered frequency pairs. This is an exact finite-register identity for the concrete gate schedule, including $M=0$.
-- source:
--   Native circuit semantics of the explicit batch layout for https://prove2.me/theorems/101fa2b6-3c12-5b49-9c0d-a8f26d365ccd. CNOT and computational-basis semantics follow Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling GL2QFT.Circuits.TrialBatch ShorCleanCodesRL ShorCleanSemanticsRL

theorem GL2QFT.Circuits.coherentTrials_batchAction
    (m W M t L N anc : ℕ) [NeZero N] (hN : N ≤ 2^W) (ht : m+(W+W)+L ≤ t)
    (label : ZMod N → Qubits L) (hlab : Function.Injective label)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (c : List (Instr t))
    (r : List (Instr ((2*M+1)*W+anc))) (hr : DecoderAction N W M anc decode r) :
    let T := wires m W M t ((2*M+1)*W+anc)
    ∃ U : EuclideanSpace ℂ (Qubits T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits T),
      (∀ v, U v = act (circUnitary (circuit m W M c r)) v) ∧
      ∀ s : Qubits m, ∃ J : EuclideanSpace ℂ (Fin M → Qubits t) →ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits T),
      ∃ pack : Outcomes N M ↪ Qubits T,
        U (basis (padTo T s)) = J (tensorArray M (act (circUnitary c) (basis (padTo t s)))) ∧
        (∀ p : Outcomes N M, J (basis (fun i => block t W N s label (p.1 i) (p.2.1 i) (p.2.2 i))) =
          basis (pack p)) ∧
        (∀ p : Outcomes N M, readOut (show W ≤ T by dsimp [T,wires,start]; omega) (pack p) =
          word W (decode N W (transcript p.1 p.2.1))) := by sorry
