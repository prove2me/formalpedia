-- Prove2me | Theorems.hex_45.hex_30.Thm_FiniteEnergyPlane_exists_dominated_graphDbarJet_zero_section_puncturedDisk
-- name    : FiniteEnergyPlane.exists_dominated_graphDbarJet_zero_section_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:24:38.660114+00:00
-- url     : https://prove2.me/theorems/45301441-36fd-53d7-8ec9-dc4183bcfbb5
-- title:
--   The graph Cauchy--Riemann jet of the zero section over an embedded punctured disk is $L^4$-dominated with two parameter derivatives
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the weight $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$; the space $J^1_{\Gamma_0}$ of weighted $L^4$ 1-jets $(g,w\,Dg)$ and the space of weighted $L^4$ 2-jets $(v,w\,Dv,w^2D^2v)$, both for the measure $w^{-2}\,dA$ on the open unit disk; the space $W^{2,4}_{\Gamma_0}$ of the cylindrical metric on $\overline D\setminus\Gamma_0$ with real boundary values and the space $W^{1,4}_{\Gamma_0}\subseteq J^1_{\Gamma_0}$, both as closed spaces of weighted $L^4$ jets; and *graph charts* $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ of width $c>0$ around $(\Gamma_0,u_0)$, which are tubular charts with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle lying in $e(B_\rho)$, and cylindrical asymptotics at the punctures. The *graph Cauchy–Riemann map*
--   $$\mathcal G_\Phi:\Lambda\times W^{2,4}_{\Gamma_0}\to J^1_{\Gamma_0}$$
--   sends $(p,x)$ to the weighted 1-jet of $z\mapsto w(z)\,G_{\Phi,\tilde J_p}(z,v(z),Dv(z))$, computed pointwise from the jet $x$ of $v$ by the chain rule. Here $G_{\Phi,\tilde J_p}$ is the fibre defect of the graph of $v$, which vanishes exactly where the tangent planes of the graph are invariant under $\Phi^*\tilde J_p$. The graph Cauchy–Riemann operator $\mathcal F_\Phi$ of `graphDbarOp_contDiffOn_puncturedDisk` is $\mathcal G_\Phi$ wherever $\mathcal G_\Phi$ lies in $W^{1,4}_{\Gamma_0}$, and $0$ elsewhere. Let $\Phi$ be a graph chart of width $c>0$ around $(\Gamma_0,u_0)$.
--
--   Write $j_p(z)=j_{\Phi,\tilde J_p}(z,0,0,0)\in\mathbb{C}\times\mathcal L^1$ for the pointwise weighted jet of the zero section (the integrand of $\mathcal G_\Phi(p,0)$), where $\mathcal L^1$ is the space of real linear maps $\mathbb{C}\to\mathbb{C}$, and $D^*=\{|z|<1\}\setminus\Gamma_0$.
--
--   Then there are $r>0$ and $g\in L^4(w^{-2}dA)$ such that:
--   - for every $p\in B(p_0,r)$, $z\mapsto j_p(z)$ is continuous on $D^*$;
--   - for every $z\in D^*$, $p\mapsto j_p(z)$ is $C^2$ on $B(p_0,r)$, and
--   $$\bigl\|D^k_p\,j_p(z)\bigr\|\le g(z)\qquad\text{for all }p\in B(p_0,r),\ k=0,1,2.$$
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.graphDbarJet_zero_section_contDiffOn_puncturedDisk` (the zero section's graph Cauchy–Riemann jet in Theorem 1.15 of Hofer–Wysocki–Zehnder (1999) is $L^4$ and $C^1$ in the parameter).
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.graphDbarJet_zero_section_contDiffOn_puncturedDisk`. The jet is `fun p z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, $g$ is `g : ℂ → ℝ` with `MemLp g 4 (cylDiskMeasure Γ₀)`, $D^*$ is `ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)`, and the bounds are `‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ g z` for `k ≤ 2`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: chart $\Phi:\dot D\times B\to\mathbb{R}\times M$, graphs $v$, section $H(\tilde J,v)$, equations (86)-(91))

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: in the setting of
`graphDbarOp_contDiffOn_puncturedDisk`, the pointwise graph Cauchy–Riemann jet of the zero section,
`J(p, z) = graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, is dominated in `L⁴(cylDiskMeasure Γ₀)`
near `p₀` together with its first two `p`-derivatives: for some `r > 0` and `g ∈ L⁴`, `J(p, ·)` is
continuous on the open unit disk minus `Γ₀` for `p ∈ B(p₀, r)`, and at every such `z` the map
`p ↦ J(p, z)` is `C²` on `B(p₀, r)` with `‖D^k_p J(p, z)‖ ≤ g z` for `k ≤ 2`. -/
theorem exists_dominated_graphDbarJet_zero_section_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ g : ℂ → ℝ, MemLp g 4 (cylDiskMeasure Γ₀) ∧
      (∀ p ∈ ball p₀ r, ContinuousOn (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0)
        (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ContDiffOn ℝ 2 (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) (ball p₀ r) ∧
        ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
          ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ g z := by
  sorry

end FiniteEnergyPlane
