-- Prove2me | Theorems.hex_2f.hex_00.Thm_GMProbEnc_balanced_coordinate_security
-- name    : GMProbEnc.balanced_coordinate_security
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:27:16.142168+00:00
-- url     : https://prove2.me/theorems/2f001361-3f65-5760-8d29-d0275b8d65f6
-- title:
--   Single-coordinate security on balanced public indices
-- statement:
--   For a probabilistic cryptosystem with unapproximable trapdoor predicate F, fix polynomial bounds on message length, test size and context size and positive polynomials U and V. For all sufficiently large admissible k, consider any public-key-dependent message context formed by a circuit of the prescribed size and one fixed coordinate j. Compare the encryption laws with that coordinate fixed to zero and to one. For any allowed one-output test, at most a 1/U(k) fraction of all public indices both have each predicate class larger than one quarter of its domain and have absolute test probability gap above 1/V(k). No message generator or secret-key computation is required of the context circuit.
-- source:
--   Derived security lemma for Goldwasser and Micali, Probabilistic Encryption, JCSS 28 (1984), Theorem 5.1, p. 284.

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

open Classical in
theorem balanced_coordinate_security (F : PredFamily) (σ : List Bool → List Bool)
    (hF : F.IsUTPWith σ) (A : PKC) (ha : A.IsPPKC F σ)
    (L Q R U V : ℕ[X]) (hu : PosPoly U) (hv : PosPoly V) :
    EventuallyIn F.idx fun k =>
      ∀ T : LineTapper, T.2.size < Q.eval k →
      ∀ n : ℕ, ∀ W : Circuit n (L.eval k), W.size ≤ R.eval k →
      ∀ j : Fin (L.eval k),
        (((F.S k).filter (fun i =>
          (∀ b : Bool, ((F.Ωv i b).card : ℝ) > (1/4) * ((F.Ω i).card : ℝ)) ∧
          let msg := fun b : Bool => List.ofFn (fun t =>
            if t = j then b else W.eval (wires n (encStr i)) t)
          Distinguishes A k T V i (msg false) (msg true))).card : ℝ)
          ≤ recip U k * ((F.S k).card : ℝ) := by sorry

end GMProbEnc
