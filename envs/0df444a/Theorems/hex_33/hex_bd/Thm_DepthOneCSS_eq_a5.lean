-- Prove2me | Theorems.hex_33.hex_bd.Thm_DepthOneCSS_eq_a5
-- name    : DepthOneCSS.eq_a5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:23.743529+00:00
-- url     : https://prove2.me/theorems/33bdb644-63c2-5421-af9c-532d5097c1c5
-- title:
--   Eq. (A5) — $\lceil d/\ell\rceil\le d_{\mathrm{part}}\le d$; $d\ge 2\ell+1$ corrects one faulty gate, $d\ge4\ell+1$ two
-- statement:
--   For a positive CSS code and a partition whose parts have at most $\ell\ge1$ qubits: $\lceil d/\ell\rceil\le d_{\mathrm{part}}\le d$. Consequently, if $d\ge2\ell+1$ then $d_{\mathrm{part}}\ge3$ and arbitrary errors on any one part are correctable; if $d\ge4\ell+1$ then $d_{\mathrm{part}}\ge\lceil d/\ell\rceil\ge5$ and arbitrary errors on any two parts are correctable.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - reading: arbitrary faults on s parts are (always) correctable → the Knill–Laflamme conditions P E†F P = c_{E,F} P hold for all operators E, F supported on the union of at most s parts (written with matrix elements between code vectors); reason: the quantum error-correction conditions the paper invokes (Appendix A 4)
--   - encoding: ⌈d/ℓ⌉ ≤ d_part for gates on at most ℓ qubits → d ≤ ℓ · d_part with 0 < ℓ; reason: equivalent in ℕ∞ for ℓ ≥ 1; a layer of gates has ℓ ≥ 1 and ⌈d/0⌉ is undefined
-- source:
--   arXiv:2610.06730v1, Eq. (A5) (Appendix A 4, PDF 16), p. 16

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (A5) (Appendix A 4, p. 16; Sec. IV C, p. 7). For a layer whose gates act on at most `ℓ`
qubits (every part of `B` has at most `ℓ` qubits), `⌈d/ℓ⌉ ≤ d_part ≤ d` (the lower bound written
`d ≤ ℓ d_part`). Consequently `d ≥ 2ℓ + 1` gives `d_part ≥ 3`, so one arbitrary faulty native gate
is corrected, and `d ≥ 4ℓ + 1` gives `d_part ≥ ⌈d/ℓ⌉ ≥ 5`, so two faulty gates are corrected. -/
theorem eq_a5 {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) (hC : C.IsValid)
    {β : Type*} [DecidableEq β] (B : ι → β) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hB : ∀ b, (univ.filter fun i => B i = b).card ≤ ℓ) :
    C.dist ≤ (ℓ : ℕ∞) * C.partDist B ∧ C.partDist B ≤ C.dist ∧
    (((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ C.dist → 3 ≤ C.partDist B ∧ KLCorrectable C (errorsOnParts B 1)) ∧
    (((4 * ℓ + 1 : ℕ) : ℕ∞) ≤ C.dist →
      5 ≤ C.partDist B ∧ KLCorrectable C (errorsOnParts B 2)) := by sorry

end DepthOneCSS
