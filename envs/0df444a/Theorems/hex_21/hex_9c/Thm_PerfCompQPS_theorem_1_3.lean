-- Prove2me | Theorems.hex_21.hex_9c.Thm_PerfCompQPS_theorem_1_3
-- name    : PerfCompQPS.theorem_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:03.983265+00:00
-- url     : https://prove2.me/theorems/219c8d9a-99fb-537e-be5a-667e48df2bc3
-- title:
--   Theorem 1.3: QMA^𝒢 = QMA^𝒢₁ over 𝒢 = {H, X, Toffoli, S}
-- statement:
--   Over the fixed gate set $\mathcal G=\{H,X,\mathrm{Toffoli},S\}$, $S=\mathrm{diag}(1,i)$: $\mathrm{QMA}_{\mathcal G}(2/3,1/3)=\mathrm{QMA}_{\mathcal G}(1,1/3)$, that is $\mathrm{QMA}^{\mathcal G}=\mathrm{QMA}^{\mathcal G}_1$.
--
--   Differences from the source:
--   - reading: QMA^𝒢_1 (subscript 1 = perfect completeness and (at most) constant soundness error, p. 2) → QMAClass Gq 1 (1/3), and QMA^𝒢 = QMAClass Gq (2/3) (1/3); reason: the paper fixes no soundness for the subscript; 1/3 matches QMA^𝒢 and is reached from the explicit 1 − 2^{−16} (milestone soundness_qma) by parallel repetition, which preserves perfect completeness
--   - encoding: QMA^𝒢 (p. 10) → the published QMAClass with the gate list Gq = [H, X, Toffoli, S]; reason: QMAClass is λmax(M) ≥ c on yes inputs and M ⪯ sI on no inputs with a polynomial-time generator; same class
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Theorem 1.3, p. 3

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Theorem 1.3 (p. 3): `QMA^𝒢 = QMA^𝒢₁` over `𝒢 = {H, X, Toffoli, S}`, read as
`QMA_𝒢(2/3, 1/3) = QMA_𝒢(1, 1/3)`. -/
theorem theorem_1_3 : QMAClass Gq (2 / 3) (1 / 3) = QMAClass Gq 1 (1 / 3) := by sorry

end PerfCompQPS
