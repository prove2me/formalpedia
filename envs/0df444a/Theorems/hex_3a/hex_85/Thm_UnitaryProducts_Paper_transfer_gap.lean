-- Prove2me | Theorems.hex_3a.hex_85.Thm_UnitaryProducts_Paper_transfer_gap
-- name    : UnitaryProducts.Paper.transfer_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:57.506168+00:00
-- url     : https://prove2.me/theorems/3a85d09d-df61-59de-9799-2da1c4628b4b
-- title:
--   Paper: transfer gap
-- statement:
--   **the unnumbered endpoint-transfer estimate** for interval windows: as `transfer_spectral_gap`,
--   with the separation
--   $\delta_t$ replaced by $\gamma_t - \varepsilon_t$ (`endpoint_gap_form`), so that
--   $\|P - P'\| \le \varepsilon_0/(\gamma_0 - \varepsilon_0) \le 2\varepsilon_0/\gamma_0$, and the
--   same at $T$. `leakage_le_of_endpoint_approximation_sharp` applies it with $\gamma_t$ the exact
--   gap of the band and rewrites the windows as the bands' index-set projectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/EndpointTransfer.lean#L89-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/EndpointTransfer.lean#L89-L107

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

theorem UnitaryProducts.Paper.transfer_gap {H U : ℝ → 𝕄} {T γ₀ γ₁ m₀ r₀ m₁ r₁ : ℝ}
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
    ‖(1-Q')*W*P'-(1-Q)*U T*P‖ ≤ ‖W-U T‖+‖P-P'‖+‖Q-Q'‖ ∧
    (‖P-P'‖ ≤ ‖H 0 - D₀‖/(γ₀-‖H 0 - D₀‖) ∧ ‖H 0 - D₀‖/(γ₀-‖H 0 - D₀‖) ≤ 2*‖H 0 - D₀‖/γ₀) ∧
    (‖Q-Q'‖ ≤ ‖H T - D₁‖/(γ₁-‖H T - D₁‖) ∧ ‖H T - D₁‖/(γ₁-‖H T - D₁‖) ≤ 2*‖H T - D₁‖/γ₁) := by sorry
