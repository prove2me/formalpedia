-- Prove2me | Theorems.hex_23.hex_b1.Thm_HHWYDecoupling_theorem_II
-- name    : HHWYDecoupling.theorem_II
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:17.346265+00:00
-- url     : https://prove2.me/theorems/23b1b42e-e23d-540c-a117-dfb83bef7385
-- title:
--   Theorem II (One-shot decoupling theorem) — $\mathbb E\|\psi^{RE}-\pi^R\otimes\phi^E\|_1\le\sqrt{|R||E|\,\mathrm{Tr}[(\phi^{AE})^2]}$
-- statement:
--   Let $A=\mathbb C^D$, $|\phi\rangle^{AA'}$ a unit vector, $V_{\mathcal N}:A'\to B\otimes E$ a Stinespring isometry of a channel $\mathcal N^{A'\to B}$, and $P$ the projection onto a subspace $R\subseteq A$ of dimension $d\ge1$. Let $U$ be Haar distributed on the unitary group of $A$, $V=\sqrt{D/d}\,PU$, and $|\psi\rangle^{RBE}=(V\otimes V_{\mathcal N})|\phi\rangle^{AA'}$ the random unnormalized state. Let $|\phi\rangle^{ABE}=(1\otimes V_{\mathcal N})|\phi\rangle^{AA'}$ and $\pi^R=P/d$. Then
--   $$\mathbb E\,\big\|\psi^{RE}-\pi^R\otimes\phi^E\big\|_1\le\sqrt{|R|\,|E|\,\mathrm{Tr}\big[(\phi^{AE})^2\big]},\qquad(3)$$
--   with $|R|=d$ and $|E|=\dim E$, and the integrand is integrable.
--
--   Differences from the source:
--   - generalization: $\phi^A$ has rank $|A|$ (p. 4 setup) → no rank assumption on $\phi^A$; reason: the proof (pp. 4–6) uses only $\mathrm{Tr}\,\phi^A=1$ (for $\mathbb E\psi^{RE}=\pi^R\otimes\phi^E$) and Lemma 2.2; full-rank $\phi^A$ is a special case
--   - encoding: $\psi^{RE}$, $\pi^R$ operators on $R\otimes E$, $R$ → operators on $A\otimes E$, $A$ supported in $R\otimes E$, $R$ ($\pi^R=P/d$); reason: the embedding preserves the trace norm; same instances
--   - encoding: $\mathbb E$ over Haar-random $U$ → Bochner integral against the normalized Haar measure `QAlgorithms.Schur.unitaryHaar D`, with integrability of the integrand asserted; reason: the integrand is continuous on a compact group; asserting integrability rules out Lean's junk value $0$
--   - encoding: a subspace $R$ with maximally mixed state $\pi^R$ → $d\ge1$; reason: $\pi^R$ is undefined for $R=0$; nondegeneracy only
--   - encoding: $A$ any finite-dimensional space with $D=|A|$ → $A=\mathbb C^{\mathrm{Fin}\,D}$ (the standard basis indexed by `Fin D`, as required by the Haar measure `QAlgorithms.Schur.unitaryHaar D`); reason: every $D$-dimensional Hilbert space is unitarily isomorphic to it, and Haar measure, trace norm and $\mathrm{Tr}[(\phi^{AE})^2]$ are invariant under the isomorphism; same instances
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Theorem II, p. 4, eq. (3)

import Mathlib
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_43.hex_22.Def_HHWYDecoupling_OneShot

open Matrix MeasureTheory
open scoped Kronecker

namespace HHWYDecoupling

/-- **Theorem II (One-shot decoupling theorem)**, arXiv:quant-ph/0702005v2, p. 4, eq. (3).
Let `A = ℂ^D`, `|ϕ⟩^{AA′}` a unit vector, `V_N : A′ → B ⊗ E` a Stinespring isometry, `P` the
projection onto a subspace `R ⊆ A` of dimension `d ≥ 1`, `U` Haar distributed on the unitary group
of `A`, `V = √(D/d) P U` and the unnormalized `|ψ⟩^{RBE} = (V ⊗ V_N)|ϕ⟩^{AA′}`. With
`ϕ^{ABE} = (1 ⊗ V_N) ϕ^{AA′} (1 ⊗ V_N)†` and `π^R = P/d`,
`E ‖ψ^{RE} − π^R ⊗ ϕ^E‖₁ ≤ √(|R| |E| Tr[(ϕ^{AE})²])` (and the integrand is integrable). -/
theorem theorem_II {D : ℕ} {α' β ε : Type} [Fintype α'] [Fintype β] [Fintype ε]
    [DecidableEq α'] [DecidableEq β] [DecidableEq ε]
    (ϕ : Fin D × α' → ℂ) (hϕ : IsUnitVec ϕ) (VN : Matrix (β × ε) α' ℂ) (hVN : IsIsometry VN)
    (P : Matrix (Fin D) (Fin D) ℂ) (hP : IsOrthProj P) (d : ℕ) (hd : P.rank = d) (hd0 : 0 < d) :
    let f : Matrix.unitaryGroup (Fin D) ℂ → ℝ := fun U =>
      WildeQIT.traceNorm (oneShotRE ϕ VN d P (U : Matrix (Fin D) (Fin D) ℂ) -
        (((d : ℂ)⁻¹ • P) ⊗ₖ WildeQIT.partialTraceLeft (phiAE ϕ VN)))
    Integrable f (QAlgorithms.Schur.unitaryHaar D) ∧
      ∫ U, f U ∂(QAlgorithms.Schur.unitaryHaar D) ≤
        Real.sqrt ((d : ℝ) * Fintype.card ε * (phiAE ϕ VN * phiAE ϕ VN).trace.re) := by sorry

end HHWYDecoupling
