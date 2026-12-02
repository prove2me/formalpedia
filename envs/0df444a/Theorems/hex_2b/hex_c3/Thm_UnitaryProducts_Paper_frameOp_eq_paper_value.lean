-- Prove2me | Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
-- name    : UnitaryProducts.Paper.frameOp_eq_paper_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:25.260393+00:00
-- url     : https://prove2.me/theorems/2bc36af6-3e13-5af4-93ce-73efd45d6b47
-- title:
--   Paper: frame Op eq paper value
-- statement:
--   The paper's corrector end value $\mathcal N(\mathrm{ad}_h)(D)$, defined entrywise (entries
--   $\mathcal N(\lambda_p-\lambda_q)D_{pq}$ in an eigenbasis, `exponentialOperators`), is the power
--   series `frameOp h D` in $\mathrm{ad}_h$ at spectral width $w<2\pi$ (§4.1, "At
--   $\Phi=\mathrm{ad}_\Omega$, the series $f(\Phi)$ is the map $f(\mathrm{ad}_\Omega)$ defined
--   before the canonical-cell construction in Lemma A.1").
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L186-L194
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L186-L194

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.frameOp_eq_paper_value {h : 𝕄} (hh : h.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwid : ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) (D : 𝕄) :
    frameOp h D = (exponentialOperators h hh D).2.2.1 := by sorry
