-- Prove2me | Theorems.hex_1b.hex_66.Thm_CliffStabSim_Update_hook_square_commutes
-- name    : CliffStabSim.Update.hook_square_commutes
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:30.961659+00:00
-- url     : https://prove2.me/theorems/1b666844-8fb8-5419-a140-ef6992912104
-- title:
--   Sec. VI B 2, Eqs. (123)-(125) — $(C^\dagger)^2$ commutes with every dressing and (anti)commutes with every Clifford factor
-- statement:
--   With $L_C$, $\mathcal D_P$ and $\mathcal D$ as in Appendix B.1, suppose all elements of $\mathcal D_P$ mutually commute (Eq. (91)). Then for every Clifford factor $C\in L_C$:
--
--   1. $(C^\dagger)^2$ commutes with every possible Pauli dressing $D\in\mathcal D$:
--   $$D\,(C^\dagger)^2=(C^\dagger)^2D\qquad\text{(Eq. (125))};$$
--   2. $(C^\dagger)^2$ commutes or anticommutes with every Clifford factor $C'\in L_C$: $[(C^\dagger)^2,C']=\pm I$.
--
--   A non-Hermitian factor $C$ hit by an ancilla error produces a controlled-$(C^\dagger)^2$ operation (Fig. 12), which dresses the effectively measured operator by $(C^\dagger)^2$; this result keeps such operators within the commuting-or-anticommuting structure.
--
--   Differences from the source:
--   - generalization: hypothesis Eq. (91): [D, D'] = I for all D, D' ∈ D → Eq. (91) only for the dressings D_C(E_P) of Clifford factors by single-qubit Pauli errors (`pauliDressings F`); reason: Definition 2 condition 2 imposes Eq. (91) on exactly these; Eq. (91) on all of D implies it, so the source's claim is the special case
--   - reading: D, 'the set of possible Pauli dressings produced by any single-qubit Pauli error or any Clifford error on the data qubits' (p. 15), with the (C†)² dressings of Sec. VI B 2 → `dressings F` = {[E, U] : E a Pauli-or-hook error, U a factor} ∪ {(C†)² : C ∈ L_C}; reason: Eqs. (77)-(80) and (92) give the dressings [E, U]; Sec. VI B 2 adds (C†)²
--   - reading: hypothesis (123): C commutes or anticommutes with every possible Pauli dressing; '(C†)² is a Pauli up to a phase by Eq. (90)' ('in our setting') → hypothesis Eq. (91) on the dressings D_C(E_P) only; reason: the paragraph works in the setting of Sec. VI, where Eq. (91) is assumed and implies (123) (Appendix B.1) and Eq. (90); no hypothesis beyond the section's is added
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VI B 2, Eqs. (123)-(125), pp. 18-19

import Mathlib
import Definitions.hex_8a.hex_7e.Def_CliffStabSim_Update_Factorization

open Matrix

namespace CliffStabSim.Update

/-- Sec. VI B 2, Eqs. (123)-(125) (arXiv:2609.16929v1, pp. 18-19): under Eq. (91), for every
Clifford factor `C` the operator `(C†)²` commutes with every possible Pauli dressing `D ∈ D`, and
consequently commutes or anticommutes with every Clifford factor. -/
theorem hook_square_commutes {n : ℕ} (F : FactoredGens n)
    (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D') :
    ∀ C ∈ LC F,
      (∀ D ∈ dressings F, D * (Cᴴ * Cᴴ) = (Cᴴ * Cᴴ) * D) ∧
        ∀ C' ∈ LC F, gcomm (Cᴴ * Cᴴ) C' = 1 ∨ gcomm (Cᴴ * Cᴴ) C' = -1 := by sorry

end CliffStabSim.Update
