-- Prove2me | Theorems.hex_1e.hex_10.Thm_Section5OrientationLayout_canonical_mixed_orientation_output_law
-- name    : Section5OrientationLayout.canonical_mixed_orientation_output_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T22:20:09.657611+00:00
-- url     : https://prove2.me/theorems/1e10cf82-3350-501b-b5ad-af8a12593c18
-- title:
--   Exact output distribution of the canonical three-example orientation circuit
-- statement:
--   Suppose the input estimate register has the computational-basis diagonal of an ensemble of encoded fixed-point estimates with transcript weights p. The canonical reversible orientation circuit, fed three independent quantum examples, realizes exactly the law obtained by applying the mathematical majority-orientation map to each fixed-point estimate and the three grid outcomes. The equality holds for every event on the raw output, even when the estimate register retains coherence.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6, three-example classical orientation on a finite register. Uses the existing canonical orientation circuit and mixed-state measurement lemma.

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement

set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement
open Section5OrientationLayout

open Classical in
theorem Section5OrientationLayout.canonical_mixed_orientation_output_law
    (n q a f : ℕ) (hn : 1 ≤ n) (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q) :
    ∃ c : Circuit gatesRev (width n q a),
      c.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n ∧
      ∀ {T : Type} [Fintype T] (x : T → Fin n → Qubits (a+1)) (p : T → ℝ)
        (σ : Matrix (DataWire n a → Bool) (DataWire n a → Bool) ℂ),
        (∀ d, (σ d d).re = ∑ t, if d = estimateBits (x t) then p t else 0) →
        ∀ (w : EuclideanSpace ℝ (Fin n)) (E : EuclideanSpace ℝ (Fin n) → Prop),
          probMixed c.unitary (section5_mixed_qex_density (split n q a) σ w)
            (fun z => E (readout f z)) =
          ∑ t : T, ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
            if E (section5_oriented_direction w (estimateVector f (x t)) z)
              then p t * section5_three_qex_weight n q z else 0 := by sorry
