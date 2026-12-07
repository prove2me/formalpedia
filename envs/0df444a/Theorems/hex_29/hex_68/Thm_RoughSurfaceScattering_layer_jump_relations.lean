-- Prove2me | Theorems.hex_29.hex_68.Thm_RoughSurfaceScattering_layer_jump_relations
-- name    : RoughSurfaceScattering.layer_jump_relations
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T13:58:46.573161+00:00
-- url     : https://prove2.me/theorems/29682201-c884-55e0-8865-1a0e650adeea
-- title:
--   Jump relations of the layer potentials across Γ ([42, Lemma 4.1])
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $P=\mathcal D\varphi+\mathcal S\psi$ with the impedance Green's function $G_k^{+(I)}(\cdot,\cdot;a)$ and the normal $n'$ pointing into $D^+$. At every $x\in\Gamma$, $P$ has limits $[P]_+$ from $D^+$ and $[P]_-$ from $D^-$, and $\partial_{n'}P$ has limits $[\partial_{n'}P]_\pm$, with
--   $$[P]_+-[P]_-=\varphi(x),\qquad [\partial_{n'}P]_+-[\partial_{n'}P]_-=-\psi(x).$$
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, jump relations (4.6)-(4.7) in the proof of Theorem 4.2, from [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Jump relations ([42, Lemma 4.1], used in (4.6)-(4.7)): for densities `φ ∈ BC^{1,α}(Γ)`,
`ψ ∈ BC^{0,α}(Γ)`, the potential `P = 𝒟φ + 𝒮ψ` (impedance Green's function `G_k^{+(I)}(·,·;a)`,
`a < inf f`, normal `n'` into `D^+`) has one-sided limits on `Γ` from `D^+` and from `D^-` with
`[P]₊ - [P]₋ = φ`, and its normal derivative `∂_{n'}P` has one-sided limits with
`[∂_{n'}P]₊ - [∂_{n'}P]₋ = -ψ`. -/
theorem layer_jump_relations (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    (∃ c d : ℂ,
      Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = φ s) ∧
    (∃ c d : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x
          (normalUp f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x
          (normalUp f s)) (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = -ψ s) := by
  sorry

end RoughSurfaceScattering
