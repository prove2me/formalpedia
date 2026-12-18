-- Prove2me | Theorems.hex_44.hex_46.Thm_ChainMapHierarchy_theorem_III_26
-- name    : ChainMapHierarchy.theorem_III_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:03.365864+00:00
-- url     : https://prove2.me/theorems/44469df3-e775-5a77-88f9-c474bc6f51ad
-- title:
--   Theorem III.26 — symmetric $\mathbb Z_4$ cycles give intra-block diagonal logical Clifford gates
-- statement:
--   Let $\tilde C$ be a nice $\mathbb Z_4$-lift of a based binary chain complex $C$, and let $\tilde\varphi$ be a $0$-cycle of the symmetric subcomplex $[\tilde C^\bullet,\tilde C_\bullet]^S$ (Eq. (96)). Then for every $0$-cochain $a$ of $C$ and every $0$-cocycle $\tilde a$ of $\tilde C$ with $\hat\pi(\tilde a)=a$,
--   $$[V^{\tilde\varphi},X_a]_{\rm grp}=(-i)^{\tilde a(\tilde\varphi(\tilde a))}Z_{\pi(\tilde\varphi(\tilde a))}\qquad\text{(Eq. (101))}.$$
--   Consequently $V^{\tilde\varphi}$ (Eq. (98)) preserves the code space of $C$. Two such $0$-cycles that are homologous in $[\tilde C^\bullet,\tilde C_\bullet]^S$ act identically on the code space.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: $C$ a based binary chain complex with a $\mathbb Z_4$-lift $\tilde C$ → no separate complex hypothesis on $C$: the lift is a $\mathbb Z_4$-complex whose boundary matrix reduces to that of $C$; reason: reduction mod 2 of $\tilde\partial^2=0$ gives $\partial^2=0$, so the hypothesis would be redundant
--   - reading: the chain map complex $[\tilde C^\bullet,\tilde C_\bullet]$ over $\mathbb Z_4$ → the chain map complex of Definition B.2 (signs $-(-1)^{|f|}$) applied to $\tilde C^\bullet$ and $\tilde C_\bullet$; reason: Definition III.14 is written over $\mathbb F_2$; Appendix B gives the version over any ring (needed for $\partial^2=0$), and the paper uses it for $\mathbb Z_4$ (p. 39); its $0$-cycles are the chain maps (Eq. (B9))
--   - encoding: a $\mathbb Z_4$-lift: $\mathbb Z_4$-modules with $C_j=\tilde C_j/2\tilde C_j$ and $\partial=\tilde\partial\bmod2$ → a based $\mathbb Z_4$-complex on the same basis whose boundary matrix reduces to that of $C$; reason: $\tilde\partial$ "as matrices" and the gate (98) presuppose a based lift on the same basis
--   - encoding: linear constraint maps $A_j:C_0\to C_0$ (Definition III.24) → constraints given as linear functionals $\varphi\mapsto\varphi_0^{\rho\sigma}-\varphi_0^{\sigma\rho}$; reason: only the joint kernel enters the definition
--   - encoding: "the logical action only depends on the homology class of $\tilde\varphi$" → cycles homologous in the symmetric subcomplex act identically on the code space; reason: this is the meaning of the clause
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.26, pp. 30-31

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.26** (Intra-block diagonal logical Clifford gates), arXiv:2609.02999v1,
pp. 30-31.

Let `C̃` (boundary matrix `bd4`) be a nice `ℤ₄`-lift of the based binary chain complex `C`, and let
`φ̃` be a `0`-cycle of the symmetric subcomplex `[C̃^•, C̃_•]^S` (Eq. (96)). Then for every
`0`-cochain `a` of `C` and every `0`-cocycle `ã` of `C̃` with `π̂(ã) = a`,
`[V^φ̃, X_a]_grp = (-i)^{ã(φ̃(ã))} Z_{π(φ̃(ã))}` (Eq. (101)). Consequently `V^φ̃` (Eq. (98)) preserves
the code space of `C`, and two such `0`-cycles that are homologous in `[C̃^•, C̃_•]^S` act
identically on it (the logical action depends only on the homology class of `φ̃`). -/
theorem theorem_III_26 (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4))
    (hlift : IsZ4Lift C bd4) (hnice : IsNiceLift C bd4)
    (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4)
    (hφt : φt ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0)
    (hsym : φt ∈ symSubcomplex (liftComplex C bd4) 0) :
    (∀ (a : C.Qubit → ZMod 2) (at' : C.ι → ZMod 4),
      at' ∈ (liftComplex C bd4).cocycles 0 → (fun x => red2 (at' x)) = C.ofQ a →
        grpComm (vS C bd4 φt) (xOp a) =
          iPow4 (-(∑ x, at' x * applyMapR φt at' x)) •
            zOp (C.toQ fun x => red2 (applyMapR φt at' x))) ∧
    Preserves (vS C bd4 φt) C.codeSpace ∧
    (∀ φt' : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4,
      φt' ∈ (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).cycles 0 →
      φt' ∈ symSubcomplex (liftComplex C bd4) 0 →
      (∃ Q ∈ symSubcomplex (liftComplex C bd4) 1,
        (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).bdMap Q = φt - φt') →
      ∀ v ∈ C.codeSpace, vS C bd4 φt *ᵥ v = vS C bd4 φt' *ᵥ v) := by sorry

end ChainMapHierarchy
