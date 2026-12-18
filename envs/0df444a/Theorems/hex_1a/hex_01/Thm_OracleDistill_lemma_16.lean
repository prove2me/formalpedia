-- Prove2me | Theorems.hex_1a.hex_01.Thm_OracleDistill_lemma_16
-- name    : OracleDistill.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:05.718119+00:00
-- url     : https://prove2.me/theorems/1a01617e-a49a-57dd-887e-dec4c6a5e9e2
-- title:
--   Lemma 16 — three-case bound on the per-block misidentification probability
-- statement:
--   (Failure probability of the error pattern identification; arXiv:2609.31596v1, Lemma 16, p. 51). Suppose the seed state satisfies the EOC (A2) for `r` errors. Let `e` be the index error pattern of a query block and `ê ∈ K_{r_seq}` the accepted candidate of the sequential recovery in this block. Then `Pr[ê ≠ e | e] ≤ 0` if `e ∈ K_r`; `≤ 4 ∑_{e' ∈ K_{r_seq}, e' ≺ e, |e ⊕ e'| > 2r} |⟨Θ_s|Z^{e⊕e'}|Θ_s⟩|²` if `e ∈ K_{r_seq}`, `e ∉ K_r`; `≤ 1` if `e ∉ K_{r_seq}` (C19). Standing assumption `r ≤ r_seq ≤ n` (PDF 45, 48); `≺` is the admissible test order `ord`.
--
--   Differences from the source:
--   - encoding: e′ ≺ e (e′ precedes e in the test order) → e′ ∈ ord ∧ ord.idxOf e′ < ord.idxOf e; reason: same relation
--   - encoding: Pr[ê ≠ e | e] → misProb Θ_s ord e, the total probability of the test outcomes whose accepted candidate differs from e on Z^e|Θ_s⟩; reason: definition (C13) written out
--   - encoding: standing assumptions r ≤ r_seq ≤ n of Sec. B 6 c → binders hr, hrseq; reason: trap 19: the section preamble
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 16, p. 51

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 16** (Failure probability of the error pattern identification; arXiv:2609.31596v1,
Lemma 16, p. 51). Suppose the seed state satisfies the EOC (A2) for `r` errors. Let `e` be the index
error pattern of a query block and `ê ∈ K_{r_seq}` the accepted candidate of the sequential recovery
in this block. Then `Pr[ê ≠ e | e] ≤ 0` if `e ∈ K_r`;
`≤ 4 ∑_{e' ∈ K_{r_seq}, e' ≺ e, |e ⊕ e'| > 2r} |⟨Θ_s|Z^{e⊕e'}|Θ_s⟩|²` if `e ∈ K_{r_seq}`, `e ∉ K_r`;
`≤ 1` if `e ∉ K_{r_seq}` (C19).
Standing assumption `r ≤ r_seq ≤ n` (PDF 45, 48); `≺` is the admissible test order `ord`. -/
theorem lemma_16 {n : ℕ} (Θs : Bits n → ℂ) (r rseq : ℕ) (hr : r ≤ rseq) (hrseq : rseq ≤ n)
    (hEOC : EOC Θs r) (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (e : Bits n) :
    (weight e ≤ r → misProb Θs ord e ≤ 0) ∧
    (r < weight e → weight e ≤ rseq →
      misProb Θs ord e ≤ 4 * ∑ e' : Bits n,
        if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧ 2 * r < weight (xorB e e') then
          ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0) ∧
    (rseq < weight e → misProb Θs ord e ≤ 1) := by sorry

end OracleDistill
