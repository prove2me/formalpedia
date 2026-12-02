-- Prove2me | Theorems.hex_31.hex_3d.Thm_UnitaryProducts_Paper_transfer_spectral_gap
-- name    : UnitaryProducts.Paper.transfer_spectral_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:57.421624+00:00
-- url     : https://prove2.me/theorems/313d5a0a-465c-5fdd-b187-2f60987cc832
-- title:
--   Paper: transfer spectral gap
-- statement:
--   the unnumbered endpoint-transfer estimate for interval windows, with the separation explicit.
--   Let $P$, $Q$ be the spectral
--   projectors of $H(0)$, $H(T)$ onto windows with collars of width $\gamma_0$, $\gamma_1$, and $P'$,
--   $Q'$ those of $D_0$, $D_1$ onto the windows widened by $\gamma_t/2$, and let
--   $\varepsilon_t = \|H(t) - D_t\| < \gamma_t/2$. Then (i) is the leakage comparison, and at each
--   endpoint the separation $\delta_t$ of the other eigenvalues of $D_t$ from the window satisfies
--   $\gamma_t - \varepsilon_t \le \delta_t$ (written $(1 - \varepsilon_t/\gamma_t)\gamma_t$) and
--   $\gamma_t/2 < \delta_t$, with $\|P - P'\| \le \varepsilon_0/\delta_0$ and
--   $\|Q - Q'\| \le \varepsilon_1/\delta_1$.
--
--   Part (i) is the paper's three-term identity (`norm_leak_sub_le_of_contraction`), with
--   $\|U(T)\| \le 1$ from unitarity; the endpoint bounds are `endpoint_projector_bound` (Weyl and
--   Davis–Kahan).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/EndpointTransfer.lean#L43-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/EndpointTransfer.lean#L43-L70

module
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.transfer_spectral_gap {H U : ℝ → 𝕄} {T γ₀ γ₁ m₀ r₀ m₁ r₁ : ℝ}
    (hT : 0 < T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hg₀ : UnitaryProducts.HasGap (hH 0 ⟨le_rfl, hT.le⟩) m₀ r₀ γ₀)
    (hg₁ : UnitaryProducts.HasGap (hH T ⟨hT.le, le_rfl⟩) m₁ r₁ γ₁)
    (D₀ D₁ : 𝕄) (hd₀ : D₀.IsHermitian) (hd₁ : D₁.IsHermitian)
    (he₀ : ‖H 0 - D₀‖ < γ₀ / 2) (he₁ : ‖H T - D₁‖ < γ₁ / 2)
    (hn₀ : (UnitaryProducts.endpointComplement hd₀ m₀ r₀ γ₀).Nonempty)
    (hn₁ : (UnitaryProducts.endpointComplement hd₁ m₁ r₁ γ₁).Nonempty) (W : 𝕄) :
    let P := UnitaryProducts.windowProj m₀ r₀ (H 0)
    let Q := UnitaryProducts.windowProj m₁ r₁ (H T)
    let P' := UnitaryProducts.windowProj m₀ (r₀+γ₀ / 2) D₀
    let Q' := UnitaryProducts.windowProj m₁ (r₁+γ₁ / 2) D₁
    let δ₀ := UnitaryProducts.endpointSeparation hd₀ m₀ r₀ γ₀ hn₀
    let δ₁ := UnitaryProducts.endpointSeparation hd₁ m₁ r₁ γ₁ hn₁
    ‖(1-Q')*W*P'-(1-Q)*U T*P‖ ≤ ‖W-U T‖+‖P-P'‖+‖Q-Q'‖ ∧
    ((1-‖H 0 - D₀‖/γ₀)*γ₀ ≤ δ₀ ∧ γ₀/2 < δ₀ ∧ ‖P-P'‖ ≤ ‖H 0 - D₀‖/δ₀) ∧
    ((1-‖H T - D₁‖/γ₁)*γ₁ ≤ δ₁ ∧ γ₁/2 < δ₁ ∧ ‖Q-Q'‖ ≤ ‖H T - D₁‖/δ₁) := by sorry
