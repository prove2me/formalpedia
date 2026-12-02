-- Prove2me | Theorems.hex_24.hex_f6.Thm_UnitaryProducts_PaperProof_gap_added_term_bound
-- name    : UnitaryProducts.PaperProof.gap_added_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:40.637063+00:00
-- url     : https://prove2.me/theorems/24f6c8ef-8316-5093-a56e-1bbae2dc520c
-- title:
--   Paper Proof: gap added term bound
-- statement:
--   The added term in Example 5.1 is bounded by a constant depending only on
--   `p,K` times `Γstar^(2-2p)/T`. The scalar inputs are the endpoint gap powers,
--   the interpolation norm, and the normalization integral, already bounded above.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L637-L683
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L637-L683

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_added_term_bound {p K Γstar cp D e₀ e₁ T : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hstar : 0 < Γstar) (hstar2 : Γstar ≤ 2)
    (hcp0 : 0 ≤ cp) (hcp : cp ≤ p * K * Γstar ^ (1 - p) / (p - 1))
    (hD0 : 0 ≤ D) (hD : D ≤ 2) (he₀ : e₀ ≤ 2 ^ p) (he₁ : e₁ ≤ 2 ^ p)
    (he0 : 0 ≤ e₀) (he1 : 0 ≤ e₁) (hT : 0 < T) :
    let c₀ := cellConstant 2
    let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
    cp * D / T * (c₀ * (e₀ + e₁) + 4 ^ p * (p / 24 + p * frameMult 2 + b) * cp * D) ≤
      gapOrderCoefficient p K * Γstar ^ (2 - 2 * p) / T := by sorry
