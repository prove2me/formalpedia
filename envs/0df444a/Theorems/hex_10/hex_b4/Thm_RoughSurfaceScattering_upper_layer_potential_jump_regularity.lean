-- Prove2me | Theorems.hex_10.hex_b4.Thm_RoughSurfaceScattering_upper_layer_potential_jump_regularity
-- name    : RoughSurfaceScattering.upper_layer_potential_jump_regularity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T03:56:09.322486+00:00
-- url     : https://prove2.me/theorems/10b40354-2ae6-583d-a15d-124069b1ee00
-- title:
--   Jump relations and boundary regularity of the upper impedance layer potentials (values, gradients, normal derivatives)
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<f(t)$ for all $t$, and use the layer potentials $\mathcal D,\mathcal S$ with kernel $G^{+(I)}_k(\cdot,\cdot;a)$ (normal $n'$ into $D^+$, $\nu=-n'$). This is the complete classical package [42, Lemma 4.1] together with the jump relations (4.19)–(4.20).
--   **(A)** If moreover $a<\inf f$, then:
--   - (i) For $\varphi\in BC^{1,\alpha}$, $\psi\in BC^{0,\alpha}$ and $u=\mathcal D\varphi+\mathcal S\psi$:
--     - the value traces $u\to u|_\Gamma\pm\varphi/2$ from $D^\pm$;
--     - the direct values are continuous;
--     - $\nabla u$ has a continuous trace from $D^+$;
--     - $u$ and $\nabla u$ are bounded on $D^+\cap\{x_2\le h\}$ for each $h>\sup f$.
--   - (ii) Uniform $C^1$ bounds on bounded open $D_0\subseteq D^+$, linear in $\|\varphi\|_{1,\alpha}$ and $\|\psi\|_{0,\alpha}$.
--
--   **(B)** Normal-derivative jumps:
--   - $\partial_\nu\mathcal D\varphi$ has a common limit from both sides (Lyapunov–Tauber);
--   - $\partial_\nu\mathcal S\psi\to-\int\partial_{n'(x)}G\,\psi\,ds\pm\psi/2$ from $D^\pm$.
--
--   *Proof sketch.*
--   1. Split $G=\Phi_k+R$, where $R$ is smooth near $\Gamma$ and decays like $(1+|x_1-y_1|)^{-3/2}$ with its derivatives. The $R$ part and the far parts are handled by dominated convergence.
--   2. The local $\Phi_k$ part on $C^{1,1}$ arcs is the classical theory: Colton–Kress Thm 3.1 for the jump relations, and Thms 3.2–3.3 for Lyapunov–Tauber and $C^{1,\alpha}$ regularity. It is uniform along $\Gamma$ because $f\in BC^{1,1}$, and linear in the density norms.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1] and the jump relations (4.19)-(4.20)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (jump relations, Lyapunov-Tauber theorem, C^{1,alpha} regularity up to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_potential_jump_regularity (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (a < finf f →
    (∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) + φ s / 2))) ∧
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2))) ∧
      Continuous (fun t => doubleLayer f k a 1 φ (gpt f t) + singleLayer f k a 1 ψ (gpt f t)) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤ C)) ∧
    (∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ,
        (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
          ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
          ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
        (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
          ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
          ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ))) ∧
    (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ s : ℝ, ∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) ∧
    (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2))) := by
  sorry

end RoughSurfaceScattering
