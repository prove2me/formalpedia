-- Prove2me | Theorems.hex_44.hex_8f.Thm_AdvFTQC_CodeSwitching_fact_3_14
-- name    : AdvFTQC.CodeSwitching.fact_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:38:49.70372+00:00
-- url     : https://prove2.me/theorems/448f0b04-5a32-54cc-9394-d72b959d5da3
-- title:
--   Fact 3.14 — Hadamard conjugation: $HZ^aH^\dagger=X^{-a}$, $H^\dagger Z^aH=X^a$, $H^{\otimes2}CX^a_{1,2}(H^\dagger)^{\otimes2}=CX^{-a}_{2,1}$
-- statement:
--   For a finite field $\mathbb F_q$ ($q=p^e$) and $a\in\mathbb F_q$, with $H|x\rangle=q^{-1/2}\sum_z e^{2\pi i\,\mathrm{tr}_{\mathbb F_q/\mathbb F_p}(xz)/p}|z\rangle$, $X^a|x\rangle=|x+a\rangle$, $Z^a|x\rangle=e^{2\pi i\,\mathrm{tr}(ax)/p}|x\rangle$ and $CX^a|x_1,x_2\rangle=|x_1,ax_1+x_2\rangle$ (Definition 3.13):
--   * $HZ^aH^\dagger=X^{-a}$;
--   * $H^\dagger Z^aH=X^a$;
--   * $H^{\otimes2}\,CX^a_{1,2}\,(H^\dagger)^{\otimes2}=CX^{-a}_{2,1}$, where $CX^a_{i,j}$ denotes $CX^a$ with control qudit $i$ and target qudit $j$.
--
--   **Formalization Note** The two qudits are `Fin 2`, with `0` the paper's qudit 1. $H^{\otimes2}$ is `hadamardPow` on `Fin 2`. $CX^{-a}_{2,1}$ is `gateCX (-a)` with both index functions composed with the swap of the two qudits.
--
--   Differences from the source:
--   - encoding: qudits 1, 2 and the operator CX^{−a}_{2,1} → qudits Fin 2 = {0, 1}; CX^{−a}_{2,1} = (gateCX (−a)).submatrix (· ∘ swap 0 1) (· ∘ swap 0 1); reason: Lean indexing; the reindexed matrix is CX^{−a} with control qudit 2 and target qudit 1
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Fact 3.14, p. 24

import Mathlib
import Definitions.hex_1a.hex_30.Def_AdvFTQC_CodeSwitching_Qudits

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Fact 3.14** (arXiv:2608.16857v2, p. 24). For a finite field `F_q` and `a ∈ F_q`:
* `H Z^a H† = X^{-a}`;
* `H† Z^a H = X^a`;
* `H^{⊗2} CX^a_{1,2} (H†)^{⊗2} = CX^{-a}_{2,1}`, where `CX^a_{i,j}` is `CX^a` with control qudit `i`
  and target qudit `j`.

Here `H|x⟩ = q^{-1/2} Σ_z e^{2πi tr(xz)/p}|z⟩`, `X^a|x⟩ = |x + a⟩`, `Z^a|x⟩ = e^{2πi tr(ax)/p}|x⟩`,
`CX^a|x₁, x₂⟩ = |x₁, a x₁ + x₂⟩` (Definition 3.13). The two qudits are `Fin 2` (`0` is the paper's
qudit 1); `CX^{-a}_{2,1}` is `CX^{-a}` with the two qudits swapped. -/
theorem fact_3_14 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    hadamard * gateZ a * (hadamard)ᴴ = gateX (-a) ∧
    (hadamard)ᴴ * gateZ a * hadamard = gateX a ∧
    (hadamardPow : Op F (Fin 2)) * gateCX a * (hadamardPow : Op F (Fin 2))ᴴ =
      (gateCX (-a)).submatrix (fun x => x ∘ Equiv.swap 0 1) (fun x => x ∘ Equiv.swap 0 1) := by sorry

end AdvFTQC.CodeSwitching
