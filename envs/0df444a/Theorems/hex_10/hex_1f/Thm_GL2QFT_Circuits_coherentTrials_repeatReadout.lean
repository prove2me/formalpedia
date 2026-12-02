-- Prove2me | Theorems.hex_10.hex_1f.Thm_GL2QFT_Circuits_coherentTrials_repeatReadout
-- name    : GL2QFT.Circuits.coherentTrials_repeatReadout
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:44:54.082331+00:00
-- url     : https://prove2.me/theorems/101fa2b6-3c12-5b49-9c0d-a8f26d365ccd
-- title:
--   Uniform repetition of a controlled state preparation with reversible readout
-- statement:
--   Let a uniformly printed circuit preserve a basis input $x$ and coherently prepare three residue registers with amplitudes $A_x(u,v,t)$. Its labels have an injective native encoding. Let the number $M$ of repetitions and the register widths be uniformly available with polynomial bounds. Suppose a reversible circuit can XOR a specified classical function of the $M$ frequency pairs into a clean answer register.
--
--   There is a uniformly printed polynomial-size Clifford+T circuit for all $M$ trials and the readout. For each basis input there is an injective encoding of the $M$ triples into physical register strings whose leading bits carry the decoded answer. The output has Euclidean distance at most $2^{-(2k+3)}$ from the vector with amplitudes $\prod_i A_x(u_i,v_i,t_i)$ on these strings. The construction permits a retained label and an arbitrary amplitude kernel for each input.
-- source:
--   Uniform circuit-composition subproblem formulated for the repeated trials of Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. Its adjustable precision, wire layout and reversible readout use the mission circuit model. Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573.

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.coherentTrials_repeatReadout
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX L : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (label : ∀ D, ZMod (N D) → Qubits (L D))
    (hcx : ∀ D, P D → Function.Injective (cx D))
    (hlab : ∀ D, P D → Function.Injective (label D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (width : ∀ F ∈ [mX, L, W], ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D, P D → f D.encData = encNat (F D))
    (bound : ∀ F ∈ [mX, L, W], ∃ c : ℕ, ∀ D, P D → F D ≤ c * (Nat.log 2 D.q + 2)^c)
    (M : FieldData → ℕ → ℕ)
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (M D k))
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2)^c)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (hdecode : HasDecoder P N W M decode)
    (A : ∀ D, X D → ZMod (N D) → ZMod (N D) → ZMod (N D) → ℂ)
    (htrial : UniformlyImplementsOn P (fun D => trialIn (cx D) (W D) (N D))
      (fun D => trialOut (cx D) (W D) (N D) (label D)) (fun D => trialMat (A D))) :
    ∃ (w : FieldData → ℕ → ℕ) (c : ∀ D k, List (Instr (w D k)))
      (u : ∀ D k, EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
      (hw : ∀ D, P D → ∀ k, mX D ≤ w D k ∧ W D ≤ w D k),
      (∀ D, P D → ∀ k v, u D k v = act (circUnitary (c D k)) v) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
        f (D.encData ++ encNat k) = encNat (w D k) ++ encLayer (c D k)) ∧
      (∃ a : ℕ, ∀ D, P D → ∀ k, (c D k).length ≤ a * (Nat.log 2 D.q + k + 2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (x : X D), ∃ pack : Outcomes (N D) (M D k) ↪ Qubits (w D k),
        (∀ p, readOut (hw D hD k).2 (pack p) =
          word (W D) (decode (N D) (W D) (transcript p.1 p.2.1))) ∧
        ‖u D k (basis (padTo (w D k) (cx D x))) -
          push pack (productState (M := M D k) (A D x))‖ ≤ (1/2 : ℝ)^(2*k+3)) := by sorry
