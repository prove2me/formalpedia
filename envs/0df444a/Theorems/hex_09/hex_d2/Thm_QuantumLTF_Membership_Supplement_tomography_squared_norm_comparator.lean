-- Prove2me | Theorems.hex_09.hex_d2.Thm_QuantumLTF_Membership_Supplement_tomography_squared_norm_comparator
-- name    : QuantumLTF.Membership.Supplement.tomography_squared_norm_comparator
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:56:46.201504+00:00
-- url     : https://prove2.me/theorems/09d2ff5c-bcb4-55e6-ba93-934d506743b8
-- title:
--   A reversible squared-norm comparison for tomography components
-- statement:
--   Given two weighted-bit integer vectors and a clean accumulator, a reversible Boolean circuit puts the strict squared-norm comparison in the accumulator’s most significant bit as long as the norm difference fits its signed range. The data and auxiliary bits outside the accumulator are preserved. This comparison selects which raw component to pass to the orientation circuit.
-- source:
--   Arithmetic supporting the real-direction recovery in Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6. Signed accumulation and its two’s-complement decoding are existing Section 5 primitives.

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.tomography_squared_norm_comparator
    {m n a w : ℕ} (c : Fin a → ℤ)
    (u v : Fin n → Fin a → Fin m)
    (p : Fin (w+1) ↪ Fin m) (anc : Fin (w+2) ↪ Fin m) (t : Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : t ∉ Set.range p) (hta : ∀ j, t ≠ anc j)
    (hut : ∀ i j, u i j ≠ t) (hvt : ∀ i j, v i j ≠ t)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p) :
    ∃ C : Circuit gatesRev m, C.size ≤ 2*(16*(w+1)+6)*(n*a*a) ∧
      ∀ z : Qubits m, z t = false → (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) →
        let L := ∑ i : Fin n, section5_integer_bit_value c (z ∘ u i)^2;
        let R := ∑ i : Fin n, section5_integer_bit_value c (z ∘ v i)^2;
        -(2:ℤ)^w ≤ L-R → L-R < (2:ℤ)^w →
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → z' j = z j) ∧
          z' (p (Fin.last w)) = decide (L < R) := by sorry
