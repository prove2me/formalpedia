-- Prove2me | Theorems.hex_24.hex_d2.Thm_RecGaussColoring_Main_T15K_lemma_2_8_robust
-- name    : RecGaussColoring.Main.T15K.lemma_2_8_robust
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:50:36.304136+00:00
-- url     : https://prove2.me/theorems/24d24594-c98e-54b9-8bdb-8ba9ad1471ee
-- title:
--   Robust Lemma 2.8: certificate extension (approximate colorings)
-- statement:
--   Robust form of Lemma 2.8 (certificate extension) for approximately strict vector colorings.
--
--   Let $0<c<c^\dagger$, $0<\tau<\nu_0(c)/2$ and $\ell\ge1$. Assume the robust standing assumptions (definition `RobustSetting`): $n_k\to\infty$; for a vanishing sequence $\kappa_k$, eventually the graphs are 3-colorable, the vectors are unit vectors with $|\langle v_i,v_j\rangle+1/2|\le\kappa_k$ on edges, $\Delta(G_k)\le n_k^{3(1+c)/(5+3c)}$, $\bar\Phi(t_k)=n_k^{-1/(5+3c)}$, $t_k>0$, the root lies in the region $W_k$, and $W_k$ has robust local covers (normalized directions, threshold $\sqrt3\,t_k$, probability $1/8$).
--
--   If $S_k$ carries an asymptotic level-$\ell$ certificate with parameters $(a_k,\lambda_k)$, where $|a_k|\le\frac12\sqrt{(1+4c)/(1+c)}$ and $0\le\lambda_k\le\sqrt{5+3c}$, then there are types $y_k\in[-\sqrt{c/(1+c)},\sqrt{c/(1+c)}]$ and sets $S'_k$ carrying an asymptotic level-$(\ell+1)$ certificate with parameters
--   $$\big(B(a_k,y_k),\ \lambda_{\mathrm{new}}(a_k,\lambda_k,y_k)-\tau\big),$$
--   with $B$ and $\lambda_{\mathrm{new}}$ as in (2.17) and Lemma 2.8. This is exactly Lemma 2.8 with the strict vector coloring replaced by an approximately strict one; the vanishing errors $\kappa_k$ are absorbed into the $o(1)$ and $o(t)$ terms of the certificate.
-- source:
--   Narang–Tang, STOC 2027 #295, Lemma 2.8 (p. 16) and Appendix A (pp. 23–25); robust variant for approximate SDP solutions

import Definitions.hex_51.hex_34.Def_RecGaussColoring_T15K_Robust

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15K

/-- Robust Lemma 2.8 (p. 16, Appendix A pp. 23–25): the certificate extension under the
standing assumptions for approximately strict vector colorings (`RobustSetting`). -/
theorem lemma_2_8_robust (c : ℝ) (hc : 0 < c) (hcD : c < cDagger)
    (D : CertificateData) (t : ℕ → ℝ) (hD : RobustSetting c D t)
    (τ : ℝ) (hτ0 : 0 < τ) (hτν : τ < nuZero c/2)
    (l : ℕ) (hl : 1 ≤ l)
    (S : (k : ℕ) → Finset (Fin (D.graph k).n)) (a lam : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ corrBound c)
    (hlam : ∀ k, 0 ≤ lam k ∧ lam k ≤ Real.sqrt (5+3*c))
    (hcert : AsymptoticCertificate D t l S a lam) :
  ∃ y : ℕ → ℝ, (∀ k, y k ∈ Set.Icc (-typeBound c) (typeBound c)) ∧
    ∃ Snew : (k : ℕ) → Finset (Fin (D.graph k).n),
      AsymptoticCertificate D t (l+1) Snew
        (fun k => transB (a k) (y k))
        (fun k => nextLambda c (a k) (lam k) (y k) τ) := by sorry

end RecGaussColoring.Main.T15K
