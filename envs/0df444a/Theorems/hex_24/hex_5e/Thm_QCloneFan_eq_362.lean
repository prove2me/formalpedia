-- Prove2me | Theorems.hex_24.hex_5e.Thm_QCloneFan_eq_362
-- name    : QCloneFan.eq_362
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:32.121149+00:00
-- url     : https://prove2.me/theorems/245e1092-b18b-5511-8c70-6af46687fbef
-- title:
--   Eqs. (360)-(362) — symmetric projection in Fock space realizes the Bužek–Hillery cloner
-- statement:
--   Creation operators acting on the vacuum are commuting variables: `a_H†, a_V†` (system, modes `0, 1`) and the last operator of each term, read as the ancilla (`H_a`, `V_a`, modes `2, 3`). Then (360) `a_H†(a_H†a_{H_a}† + a_V†a_{V_a}†) = √3[√(2/3)((a_H†)²/√2!)a_{H_a}† + √(1/3)(a_H†a_V†)a_{V_a}†]`; after the normalization `1/√3` this is (361) `|H⟩ ↦ √(2/3)|2H⟩|H⟩_a + √(1/3)|H,V⟩|V⟩_a`, and likewise (362) `|V⟩ ↦ √(2/3)|2V⟩|V⟩_a + √(1/3)|H,V⟩|H⟩_a`; under `|2H⟩ ↦ |00⟩`, `|H,V⟩ ↦ (|01⟩+|10⟩)/√2`, `|2V⟩ ↦ |11⟩`, `|H⟩_a ↦ |0⟩_R`, `|V⟩_a ↦ |1⟩_R` these are exactly the Bužek–Hillery transformations (47)-(48).
--
--   Differences from the source:
--   - reading: "the last bosonic operators are acting as ancillary qubits" → ancilla modes H_a, V_a distinct from the system modes H, V; reason: the identification the text makes after (360)
--   - encoding: creation operators acting on the vacuum → commuting variables of MvPolynomial (Fin 4) ℂ; normalized Fock states via fockToQubit; reason: bosonic creation operators commute; |n⟩ = Π(a†)^n/√(n!)|vac⟩
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. X.B, Eqs. (360)-(362), p. 79

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. X.B, Eqs. (360)-(362)** (arXiv:1301.2956v4, p. 80; Simon et al.). Creation operators acting
on the vacuum are commuting variables: `a_H†, a_V†` (system, modes `0, 1`) and the last operator of
each term, read as the ancilla (`H_a`, `V_a`, modes `2, 3`). Then (360)
`a_H†(a_H†a_{H_a}† + a_V†a_{V_a}†) = √3[√(2/3)((a_H†)²/√2!)a_{H_a}† + √(1/3)(a_H†a_V†)a_{V_a}†]`;
after the normalization `1/√3` this is (361) `|H⟩ ↦ √(2/3)|2H⟩|H⟩_a + √(1/3)|H,V⟩|V⟩_a`, and
likewise (362) `|V⟩ ↦ √(2/3)|2V⟩|V⟩_a + √(1/3)|H,V⟩|H⟩_a`; under `|2H⟩ ↦ |00⟩`,
`|H,V⟩ ↦ (|01⟩+|10⟩)/√2`, `|2V⟩ ↦ |11⟩`, `|H⟩_a ↦ |0⟩_R`, `|V⟩_a ↦ |1⟩_R` these are exactly the
Bužek–Hillery transformations (47)-(48). -/
theorem eq_362 :
    let aH : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let aV : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
    let bH : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
    let bV : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
    let C : ℝ → MvPolynomial (Fin 4) ℂ := fun z => MvPolynomial.C (z : ℂ)
    aH * (aH * bH + aV * bV) =
      C (Real.sqrt 3) * (C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aH ^ 2) * bH +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bV) ∧
    C (1 / Real.sqrt 3) * aH * (aH * bH + aV * bV) =
      C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aH ^ 2) * bH +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bV ∧
    C (1 / Real.sqrt 3) * aV * (aH * bH + aV * bV) =
      C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aV ^ 2) * bV +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bH ∧
    fockToQubit (C (1 / Real.sqrt 3) * aH * (aH * bH + aV * bV)) = bhU0 ∧
    fockToQubit (C (1 / Real.sqrt 3) * aV * (aH * bH + aV * bV)) = bhU1 := by sorry

end QCloneFan
