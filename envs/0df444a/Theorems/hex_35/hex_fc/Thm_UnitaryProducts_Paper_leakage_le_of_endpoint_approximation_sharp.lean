-- Prove2me | Theorems.hex_35.hex_fc.Thm_UnitaryProducts_Paper_leakage_le_of_endpoint_approximation_sharp
-- name    : UnitaryProducts.Paper.leakage_le_of_endpoint_approximation_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:41.627593+00:00
-- url     : https://prove2.me/theorems/35fc0fc6-cd6c-5cd1-8aec-ed3ae2283031
-- title:
--   Paper: leakage le of endpoint approximation sharp
-- statement:
--   Unnumbered support for Remark 3.8: endpoint projector bounds in index form,
--   with the leakage-operator comparison, for an evolution on `[0,T]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L177-L198
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean#L177-L198

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.leakage_le_of_endpoint_approximation_sharp {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU : IsEvolution H U 0 T)
    {S₀ S₁ : Finset (Fin d)}
    (hS₀ : IsBand (hH 0 ⟨le_rfl, hT.le⟩) S₀) (hS₁ : IsBand (hH T ⟨hT.le, le_rfl⟩) S₁)
    {D₀ D₁ : 𝕄} (hd₀ : D₀.IsHermitian) (hd₁ : D₁.IsHermitian)
    (he₀ : ‖H 0 - D₀‖ < bandGap _ hS₀ / 2) (he₁ : ‖H T - D₁‖ < bandGap _ hS₁ / 2) (W : 𝕄) :
    let P₀ := bandProj S₀ (H 0)
    let P₁ := bandProj S₁ (H T)
    let P'₀ := bandProj S₀ D₀
    let P'₁ := bandProj S₁ D₁
    let ε₀ := ‖H 0-D₀‖
    let ε₁ := ‖H T-D₁‖
    let Γ₀ := bandGap _ hS₀
    let Γ₁ := bandGap _ hS₁
    ‖(1-P'₁)*W*P'₀-(1-P₁)*U T*P₀‖ ≤ ‖W-U T‖+‖P₀-P'₀‖+‖P₁-P'₁‖ ∧
    ‖P₀-P'₀‖ ≤ ε₀/(Γ₀-ε₀) ∧ ‖P₁-P'₁‖ ≤ ε₁/(Γ₁-ε₁) := by sorry
