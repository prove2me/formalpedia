-- Prove2me | Theorems.hex_22.hex_06.Thm_StabExtentRank_lemma_4_4
-- name    : StabExtentRank.lemma_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:22.23062+00:00
-- url     : https://prove2.me/theorems/22061afa-55ac-53d1-b9d8-5ca0df5fb686
-- title:
--   Lemma 4.4 — a low-deficit basis of a code
-- statement:
--   Let $C$ be a stabilizer code on $2n$ qubits of dimension $d$ that contains a normalized stabilizer state $|s\rangle$ with $a(|s\rangle)\le a$. Then every $|v\rangle\in C$ satisfies
--   $$\Lambda_M(|v\rangle)^2\le2^a\,d\,\||v\rangle\|^2.\tag{4.6}$$
--
--   This replaces Lemma 3.1 in the operator argument.
--
--   Differences from the source:
--   - encoding: a deficit bound a → a ∈ ℕ; reason: the deficit is an integer (Definition 4.1), so a real bound a can be replaced by ⌊a⌋, which only strengthens 2^a
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 4.4, p. 15

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 4.4 (A low-deficit basis of a code; arXiv:2610.06819v1, p. 15). If a stabilizer code
`C` on `2n` qubits of dimension `d` contains a normalized stabilizer state `s` with `a(s) ≤ a`, then
every `v ∈ C` satisfies `Λ_M(v)² ≤ 2^a d ‖v‖²` (eq. (4.6)). -/
theorem lemma_4_4 {n : ℕ} (C : Submodule ℂ (QState (n + n))) (hC : IsStabilizerCode C)
    (a : ℕ) (s : QState (n + n)) (hs : IsStabilizerState s) (hsC : s ∈ C)
    (hsa : deficit s ≤ a) (v : QState (n + n)) (hv : v ∈ C) :
    lamM v ^ 2 ≤ (2 : ℝ) ^ a * (Module.finrank ℂ C : ℝ) * normSq v := by sorry

end StabExtentRank
