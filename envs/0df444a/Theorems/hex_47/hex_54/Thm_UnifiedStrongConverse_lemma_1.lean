-- Prove2me | Theorems.hex_47.hex_54.Thm_UnifiedStrongConverse_lemma_1
-- name    : UnifiedStrongConverse.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:05.993675+00:00
-- url     : https://prove2.me/theorems/47548782-5774-5bda-abda-98e34270108f
-- title:
--   Lemma 1 — data processing for $K^{(c)}$, $K^{(q)}$ (14)-(15) and $K^{(c)}(A;B)\ge K^{(c)}(A;BC)$ for an appended product system (16)
-- statement:
--   Let $D$ be a generalized divergence and $\rho^{AB}$ a state.
--   (14) If $D$ has Property 1 and $E^{B\to C}$ is CPTP, $\rho^{AC}=(\mathrm{id}_A\otimes E)(\rho^{AB})$: $K^{(c)}(A;B)_\rho\ge K^{(c)}(A;C)_\rho$.
--   (15) Under the same hypotheses, $K^{(q)}(A;B)_\rho\ge K^{(q)}(A;C)_\rho$.
--   (16) If $D$ has Properties 1 and 2 and $\rho^{ABC}=\rho^{AB}\otimes\rho^C$ for a state $\rho^C$: $K^{(c)}(A;B)_\rho\ge K^{(c)}(A;BC)_\rho$ (systems ordered $A$, then $BC$).
--
--   Differences from the source:
--   - encoding: real-valued divergence $D$ and infima $K$ → values in `EReal` ($[-\infty,+\infty]$); reason: Rényi divergences and the infima can be $\pm\infty$; Lean convention, same instances
--   - reading: the standing generalized divergence with its properties → Property 1 for (14), (15); Properties 1 and 2 for (16); reason: the properties each clause's proof uses ((18) data processing; (22) Property 2, and Property 1 to reorder $(AB)C$ as $A(BC)$)
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 1, p. 5, Eqs. (14)-(16)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 1** (arXiv:1205.1712v3, Lemma 1, p. 5, Eqs. (14)-(16)). For a generalized divergence
`D` and a state `ρ^{AB}`: (14) with Property 1, `K^(c)(A;B)_ρ ≥ K^(c)(A;C)_ρ` for
`ρ^{AC} = (id_A ⊗ E^{B→C})(ρ^{AB})`, `E` CPTP; (15) the same for `K^(q)`; (16) with Properties 1
and 2, `K^(c)(A;B)_ρ ≥ K^(c)(A;BC)_ρ` for `ρ^{ABC} = ρ^{AB} ⊗ ρ^C` (systems ordered `A × (B × C)`). -/
theorem lemma_1 (D : GenDiv) :
    (Prop1 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ) (E : MatrixMap B C ℂ),
      IsDensity ρ → IsCPTP E → Kc D (idTensor A E ρ) ≤ Kc D ρ) ∧
    (Prop1 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ) (E : MatrixMap B C ℂ),
      IsDensity ρ → IsCPTP E → Kq D (idTensor A E ρ) ≤ Kq D ρ) ∧
    (Prop1 D → Prop2 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B]
      [DecidableEq B] [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ)
      (ρC : Matrix C C ℂ), IsDensity ρ → IsDensity ρC →
      Kc D (Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (ρ ⊗ₖ ρC)) ≤
        Kc D ρ) := by sorry

end UnifiedStrongConverse
