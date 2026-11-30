-- Prove2me | Theorems.hex_29.hex_1a.Thm_KRS2010_main_results
-- name    : KRS2010.main_results
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:33:54.462714+00:00
-- url     : https://prove2.me/theorems/291a48cb-98e0-5d5f-8e94-c8fc1fcc1a81
-- title:
--   Complete mathematical results of Kyprianou, Rivero and Song (2010)
-- statement:
--   The following ten independently quantified assertions hold.
--
--   **Theorem 1.1: barrier optimality from eventual monotonicity.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume the filtration is right-continuous and complete at time zero. For an admissible strategy $D$, write $v_D(x)$ for expected discounted dividends paid on the closed interval from zero to ruin. No right-jump dividend may exceed the nonnegative available reserve at or before ruin. Let $v_*(x)$ be the supremum of these values. Suppose $W$ is continuously differentiable on $(0,\infty)$ and twice continuously differentiable there if $X$ has unbounded variation. Then $a^*$ is the greatest element of $S$. If $d$ is nondecreasing on $[a^*,\infty)$, for every $x\ge0$, the barrier strategy at $a^*$ is admissible, its dividend value equals the scale-function barrier value, and this equals $v_*(x)$.
--
--   **Theorem 1.2: barrier optimality for log-convex Lévy densities.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume the filtration is right-continuous and complete at time zero. For an admissible strategy $D$, write $v_D(x)$ for expected discounted dividends paid on the closed interval from zero to ruin. No right-jump dividend may exceed the nonnegative available reserve at or before ruin. Let $v_*(x)$ be the supremum of these values. Suppose $\pi$ is log-convex on $(0,\infty)$. Then $a^*$ is the greatest element of $S$. For every $x\ge0$, the barrier strategy at $a^*$ is admissible, its dividend value equals the scale-function barrier value, and this equals $v_*(x)$.
--
--   **Theorem 1.3: ultimate strict convexity and Gaussian smoothness.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. If $\pi$ is log-convex on $(0,\infty)$, then $a^*$ is the greatest element of $S$, $W\in C^1(0,\infty)$ and both $W$ and $W'$ are strictly convex on $(a^*,\infty)$. If $\sigma>0$, then $W\in C^2(0,\infty)$.
--
--   **Theorem 2.1: tilted scale concavity and convexity of the derivative.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. Fix $q\ge0$ and its $q$-scale function $W$. Write $b=\Phi(q)$ for the largest nonnegative root of $\psi(b)=q$, $g(x)=e^{-bx}W(x)$ and $T(x)=\int_x^\infty\pi(y)\,dy$. Suppose $T$ is log-convex. Then $g$ is concave on $(0,\infty)$. If $b=q=0$, $W'$ is convex on $(0,\infty)$ and $W\in C^2(0,\infty)$ when $\sigma>0$. If $b>0$ or $q>0$, and $\pi$ is additionally log-convex, then $T$ is log-convex, $g'$ is nonincreasing and convex, the greatest minimiser $a^*$ of the extended scale derivative on $[0,\infty)$ exists, $W\in C^1(0,\infty)$, both $W$ and $W'$ are strictly convex on $(a^*,\infty)$, and $\sigma>0$ implies $W\in C^2(0,\infty)$.
--
--   **Lemma 2.2: convex potential density of a subordinator.**
--
--   Let $Y$ be a subordinator with drift $d\ge0$, killed at an independent exponential time of rate $\eta\ge0$, with no killing when $\eta=0$. Let its Lévy measure $\nu$ have a nonnegative log-convex density $p$ on $(0,\infty)$. Assume the Laplace exponent and increment transform agree with the killed Lévy triplet. Let $U$ be the undiscounted occupation measure before killing. Then the restriction of $U$ to $(0,\infty)$ has a nonnegative nonincreasing convex density $u$. If $d>0$, this density can be chosen continuously differentiable on $(0,\infty)$.
--
--   **Lemma 2.3: descending ladder Bernstein exponent and Lévy density.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. Let $q\ge0$ and $b=\Phi(q)$ be the largest nonnegative root of $\psi(b)=q$. There exist a nonnegative killing rate $\eta$ and a continuous Bernstein exponent $k$ on $[0,\infty)$ with drift $\sigma^2/2$ and positive-jump Lévy density $p_q(x)=\int_0^\infty e^{-bs}\pi(x+s)\,ds$, satisfying $(\theta-b)k(\theta)=\psi(\theta)-q$ for every $\theta\ge0$. The killing rate is $q/b$ for $b>0$ and the right-hand limit of $\psi(\theta)/\theta$ at zero for $b=0$. Also $\lim_{\theta\to\infty}k(\theta)/\theta=\sigma^2/2$, and for $x>0$ the tail of $p_q$ is finite and equals $e^{bx}\int_x^\infty e^{-by}T(y)\,dy$, where $T(y)=\int_y^\infty\pi(z)\,dz$. If $\pi$ is nonincreasing, then $p_q$ is nonincreasing. The exponent is the normalised descending ladder exponent specified by the Wiener–Hopf identity, including its continuous value at the removable singularity.
--
--   **Lemma 4.1: generator domain and continuity of barrier values.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $a>0$, the barrier-value function $v_a$ is continuously differentiable on $(0,\infty)$, its compensated jump integral is absolutely integrable at each $x>0$, and its generator $\Gamma v_a$ is continuous on $(0,a)$.
--
--   **Lemma 4.2: harmonicity below a positive barrier.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $a>0$ and every $0<x<a$, the compensated jump integral for $v_a$ is integrable and $(\Gamma-q)v_a(x)=0$.
--
--   **Lemma 4.3: nonpositive discounted generator of the candidate.**
--
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $x>0$, the compensated jump integral of the candidate $v_{a^*}$ is integrable and $(\Gamma-q)v_{a^*}(x)\le0$.
--
--   **Section 3: log-convex densities outside the completely monotone class.**
--
--   For $0<\lambda_2<\lambda_1<2$ define $p(x)=x^{-1-\lambda_1}$ for $0<x<1$ and $p(x)=x^{-1-\lambda_2}$ for $x\ge1$. For $0<\lambda<1$, put $\alpha=1/(1-\lambda)$ and define $r(x)=e^{2-x}$ for $0<x<\alpha$ and $r(x)=e^{1-\lambda x}$ for $x\ge\alpha$. Both densities are log-convex and nonincreasing, and each satisfies $\int_0^\infty(1\wedge x^2)f(x)\,dx<\infty$. The first is not differentiable at $1$ and the second is not differentiable at $\alpha$. Hence neither is completely monotone.
-- source:
--   Original derived conjunction of the nine numbered results and the two explicit Section 3 example families. Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      (MonotoneOn (scaleDeriv W) (Ici (KRS2010.aStar W)) → (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧ (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π),
      IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b)
    (htail : KRS2010.LogConvexPositive (KRS2010.tail π)),
      ConcaveOn ℝ (Ioi 0) (KRS2010.tilted W b) ∧
      (b = 0 → q = 0 → ConvexOn ℝ (Ioi 0) (deriv W) ∧
        (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) ∧
      ((0 < b ∨ 0 < q) → KRS2010.LogConvexPositive π →
        KRS2010.LogConvexPositive (KRS2010.tail π) ∧
        AntitoneOn (deriv (KRS2010.tilted W b)) (Ioi 0) ∧
        ConvexOn ℝ (Ioi 0) (deriv (KRS2010.tilted W b)) ∧
        IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0)))) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (death : Ω → WithTop ℝ≥0)
    (η d : ℝ) (ν U : Measure ℝ) (φ p : ℝ → ℝ)
    (hKilled : Kyprianou.Ch05.IsKilledSubordinator P Y death η)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet η d ν φ)
    (hLaplace : ∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
      (∫ ω, Real.exp (-θ * Y t ω) ∂P) =
        Real.exp (-(t : ℝ) * (φ θ - η)))
    (hPotential : Kyprianou.Ch05.IsKilledPotential P Y death 0 U)
    (hp : KRS2010.PositiveDensity ν p)
    (hlc : KRS2010.LogConvexPositive p),
      ∃ u : ℝ → ℝ,
      Measurable (fun z : ℝ => if 0 < z then u z else 0) ∧
      (∀ x > (0 : ℝ), 0 ≤ u x) ∧
      U.restrict (Ioi (0 : ℝ)) =
        volume.withDensity (fun z : ℝ => if 0 < z then ENNReal.ofReal (u z) else 0) ∧
      AntitoneOn u (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) u ∧
      (0 < d → ContDiffOn ℝ 1 u (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b),
      ∃ η : ℝ, ∃ k : ℝ → ℝ,
      Kyprianou.Ch05.IsKilledLaplaceTriplet η (X.σ^2/2)
        (volume.withDensity (fun x : ℝ =>
          if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) k ∧
      ContinuousOn k (Ici 0) ∧
      (∀ θ : ℝ, 0 ≤ θ → (θ-b)*k θ = X.ψ θ - q) ∧
      (0 < b → η = q/b) ∧
      (b = 0 → Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0) (𝓝 η)) ∧
      (Tendsto (fun θ : ℝ => k θ / θ) atTop (𝓝 (X.σ^2/2))) ∧
      (∀ x > (0 : ℝ), IntegrableOn (KRS2010.ladderDensity π b) (Ioi x) ∧
        KRS2010.tail (KRS2010.ladderDensity π b) x =
          Real.exp (b*x) * ∫ y in Ioi x, Real.exp (-b*y) * KRS2010.tail π y) ∧
      (AntitoneOn π (Ioi 0) → AntitoneOn (KRS2010.ladderDensity π b) (Ioi 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ a : ℝ, 0 < a →
      ContDiffOn ℝ 1 (barrierValue W a) (Ioi 0) ∧
      (∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W a) x) ∧
      ContinuousOn (X.generator (barrierValue W a)) (Ioo 0 a)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ a x : ℝ, 0 < x → x < a →
      X.GeneratorIntegrable (barrierValue W a) x ∧
      X.generator (barrierValue W a) x - q * barrierValue W a x = 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W),
      ∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W (KRS2010.aStar W)) x ∧
      X.generator (barrierValue W (KRS2010.aStar W)) x -
        q * barrierValue W (KRS2010.aStar W) x ≤ 0) ∧
  ((∀ l₁ l₂ : ℝ, 0 < l₂ → l₂ < l₁ → l₁ < 2 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) ∧
      AntitoneOn (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (1))) ∧
      (∀ l : ℝ, 0 < l → l < 1 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) ∧
      AntitoneOn (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (1/(1-l))))) := by sorry
