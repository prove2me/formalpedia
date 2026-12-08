-- Prove2me | Theorems.hex_0e.hex_e6.Thm_StabExtentRank_lemma_3_2
-- name    : StabExtentRank.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:24.352631+00:00
-- url     : https://prove2.me/theorems/0ee66240-c687-557f-a70d-33050820cddd
-- title:
--   Lemma 3.2 — code merging
-- statement:
--   Let $C_1,C_2$ be stabilizer codes on the same $n$ qubits, with dimensions $d_1,d_2$ and orthogonal projectors $P_1,P_2$. If $\|P_1P_2\|_{\mathrm{op}}=\eta>0$, then there is a stabilizer code $C\supseteq C_1\cup C_2$ with
--   $$\dim C\le\frac{d_1d_2}{\eta^2}.$$
--
--   Code merging lets the clustering procedure grow a code around several stabilizer states while controlling its dimension.
--
--   Differences from the source:
--   - encoding: the projectors P_1, P_2 of C_1, C_2 → any matrices P_i with P_i² = P_i, P_i† = P_i and fixed space C_i; reason: the orthogonal projector onto a subspace exists and is unique, so this is the paper's P_i
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 3.2, p. 11

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 3.2 (Code merging; arXiv:2610.06819v1, p. 11). Let `C₁, C₂` be stabilizer codes on the
same qubits with dimensions `d₁, d₂` and orthogonal projectors `P₁, P₂`. If
`‖P₁ P₂‖_op = η > 0`, there is a stabilizer code containing both, of dimension at most
`d₁ d₂ / η²`. -/
theorem lemma_3_2 {n : ℕ} (C₁ C₂ : Submodule ℂ (QState n)) (hC₁ : IsStabilizerCode C₁)
    (hC₂ : IsStabilizerCode C₂) (P₁ P₂ : Op n) (hP₁ : IsOrthProj P₁ C₁) (hP₂ : IsOrthProj P₂ C₂)
    (η : ℝ) (hη : opNorm (P₁ * P₂) = η) (hηpos : 0 < η) :
    ∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧
      (Module.finrank ℂ C : ℝ) ≤
        (Module.finrank ℂ C₁ : ℝ) * (Module.finrank ℂ C₂ : ℝ) / η ^ 2 := by sorry

end StabExtentRank
