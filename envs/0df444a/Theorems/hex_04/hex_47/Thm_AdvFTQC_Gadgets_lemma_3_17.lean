-- Prove2me | Theorems.hex_04.hex_47.Thm_AdvFTQC_Gadgets_lemma_3_17
-- name    : AdvFTQC.Gadgets.lemma_3_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:38:54.798668+00:00
-- url     : https://prove2.me/theorems/0447ae7f-00aa-5c6e-9fa3-e7b38974e2f6
-- title:
--   Lemma 3.17 — unique Pauli decomposition of operators and superoperators; the support is the union of the Pauli supports
-- statement:
--   For a finite set $X$ of $q$-dimensional qudits over $\mathbb F_q$:
--   1. every operator $A\in\mathbb C^{\mathbb F_q^X\times\mathbb F_q^X}$ has a unique decomposition $A=\sum_P\alpha_PP$ as a linear combination of the Pauli operators $P=X^aZ^b$ ($a,b\in\mathbb F_q^X$), and $\mathrm{supp}(A)=\bigcup_{P:\alpha_P\ne0}\mathrm{supp}(P)$;
--   2. every superoperator $A$ on $\mathbb C^{\mathbb F_q^X\times\mathbb F_q^X}$ has a unique decomposition $A=\sum_P\alpha_PP$ as a linear combination of the Pauli superoperators $P:\rho\mapsto X^aZ^b\rho X^{a'}Z^{b'}$, and $\mathrm{supp}(A)=\bigcup_{P:\alpha_P\ne0}\mathrm{supp}(P)$.
--
--   Differences from the source:
--   - encoding: n q-dimensional qudits [n] over F_q (q = p^e) → qudits are a finite type X, basis vectors X → F for a finite field F (q = card F, p = ringChar F); reason: relabelling; every finite field is an F_q; same instances
--   - encoding: supp(A) is the minimal S ⊆ [n] with A = A_S ⊗ I_{[n]∖S} (operators and superoperators, p. 19) → opSupp / supSupp: the intersection of all S with A = A_S ⊗ I (for a superoperator, tested on the product operators A_S ⊗ B); reason: the family of such S is closed under intersection, so its intersection is the minimal one; product operators span all operators
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.17, p. 25

import Mathlib
import Definitions.hex_5b.hex_cf.Def_AdvFTQC_Gadgets_Qudits

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-- **Lemma 3.17** (Breuckmann–Golowich–Vazirani, arXiv:2608.16857v2, p. 25). On a finite set `X`
of `F_q`-qudits: (1) every operator `A` has a unique decomposition `A = Σ_P α_P P` into the Pauli
operators `P = X^a Z^b`, and `supp(A) = ⋃_{α_P ≠ 0} supp(P)`; (2) every superoperator `A` has a
unique decomposition `A = Σ_P α_P P` into the Pauli superoperators `P : ρ ↦ X^a Z^b ρ X^{a'} Z^{b'}`,
and `supp(A) = ⋃_{α_P ≠ 0} supp(P)`. -/
theorem lemma_3_17 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {X : Type} [Fintype X] [DecidableEq X] :
    (∀ A : Op F X,
      (∃! α : (X → F) × (X → F) → ℂ, A = ∑ P, α P • pauli P.1 P.2) ∧
      ∀ α : (X → F) × (X → F) → ℂ, A = ∑ P, α P • pauli P.1 P.2 →
        opSupp A = (Finset.univ.filter fun P => α P ≠ 0).biUnion
          fun P => opSupp (pauli P.1 P.2)) ∧
    (∀ A : SupOp F X X,
      (∃! α : ((X → F) × (X → F)) × ((X → F) × (X → F)) → ℂ,
        A = ∑ P, α P • pauliSup P.1.1 P.1.2 P.2.1 P.2.2) ∧
      ∀ α : ((X → F) × (X → F)) × ((X → F) × (X → F)) → ℂ,
        A = ∑ P, α P • pauliSup P.1.1 P.1.2 P.2.1 P.2.2 →
        supSupp A = (Finset.univ.filter fun P => α P ≠ 0).biUnion
          fun P => supSupp (pauliSup P.1.1 P.1.2 P.2.1 P.2.2)) := by sorry

end AdvFTQC.Gadgets
