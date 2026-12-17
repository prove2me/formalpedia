-- Prove2me | Theorems.hex_3b.hex_90.Thm_GaussFlowTest_lemma_D_3
-- name    : GaussFlowTest.lemma_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:29.364947+00:00
-- url     : https://prove2.me/theorems/3b90079a-c45f-528f-91ee-2763333c63b3
-- title:
--   Lemma D.3 — local rejection bound $R(\psi)\ge h_{q,\lambda}(d^2)$ from $\|(I-P)D(g^{\otimes q})[\eta]\|^2\ge\lambda$
-- statement:
--   Let $q\ge1$, $P$ an orthogonal projector on $H^{\otimes q}$ with $Pg^{\otimes q}=g^{\otimes q}$ (D.26) for a unit $g$, $\eta$ a unit vector with $\langle g,\eta\rangle=0$, and $0<\lambda\le q$ with $\|(I-P)D(g^{\otimes q})[\eta]\|^2\ge\lambda$ (D.27), where $D(g^{\otimes q})[\eta]=\sum_a g^{\otimes(a-1)}\otimes\eta\otimes g^{\otimes(q-a)}$ (D.2). Then for every $0\le d\le1$ the state $\psi=\sqrt{1-d^2}\,g+d\,\eta$ satisfies $R(\psi)\ge h_{q,\lambda}(d^2)$ (D.28), with $h_{q,\lambda}(d^2)=[\sqrt\lambda\,d(1-d^2)^{(q-1)/2}-\sqrt{1-\lambda/q}\,\|w\|]_+^2$, $\|w\|^2=1-(1-d^2)^q-qd^2(1-d^2)^{q-1}$ (D.23)-(D.25).
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - generalization: $g$ a closest target and $\psi$ the closest-target decomposition (D.10) with $0<d_T<1$ → any unit $g$ with $Pg^{\otimes q}=g^{\otimes q}$, any unit $\eta\perp g$, any $0\le d\le1$; reason: the proof uses only the decomposition and $\langle g,\eta\rangle=0$; the source case is the instance $d=d_T(\psi)$
-- source:
--   arXiv:2609.40270v1, Lemma D.3, p. 26

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma D.3** (rejection bound from a closest-target expansion), arXiv:2609.40270v1, p. 26.
If `P g^{⊗q} = g^{⊗q}` (D.26) and `‖(I − P) D(g^{⊗q})[η]‖² ≥ λ` with `0 < λ ≤ q` (D.27), then
`ψ = √(1 − d²) g + d η` satisfies `R(ψ) ≥ h_{q,λ}(d²)` (D.28). Stated for every unit `g`, every unit
`η ⊥ g` and every `0 ≤ d ≤ 1` (the closest-target decomposition (D.10) is a special case). -/
theorem lemma_D_3 {ι : Type*} (q : ℕ) (hq : 1 ≤ q) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (g η : Ell2 ι) (hg : ‖g‖ = 1) (hη : ‖η‖ = 1) (hgη : inner ℂ g η = 0)
    (hPg : proj K (tpow q g) = tpow q g) (lam : ℝ) (hlam0 : 0 < lam) (hlamq : lam ≤ q)
    (hQ : lam ≤ rejNorm K (dTensor q g η)) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    hql q lam (d ^ 2) ≤
      rejProb K (((Real.sqrt (1 - d ^ 2) : ℝ) : ℂ) • g + ((d : ℝ) : ℂ) • η) := by sorry

end GaussFlowTest
