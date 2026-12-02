-- Prove2me | Theorems.hex_0e.hex_57.Thm_UnitaryProducts_Paper_comparison_integrated_difference
-- name    : UnitaryProducts.Paper.comparison_integrated_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:50.76539+00:00
-- url     : https://prove2.me/theorems/0e57401f-4990-5f50-b309-8806206b9067
-- title:
--   Paper: comparison integrated difference
-- statement:
--   Section 1, the comparison lemma specialized to the integrated Hamiltonian difference.
--   This is the mathematical specialization described in the comparison with Burgarth et al.;
--   no assertion about the contents of an external document is encoded. Regulated generators,
--   including discontinuous ones, suffice.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L275-L291
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L275-L291

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.comparison_integrated_difference {K G U V : ℝ → 𝕄} {T : ℝ} (hT : 0 ≤ T)
    (hKr : IsRegulated K 0 T) (hGr : IsRegulated G 0 T)
    (hU : IsEvolution K U 0 T) (hV : IsEvolution G V 0 T) :
    let Y := fun t ↦ ∫ s in 0..t, K s - G s
    star (U T) * (1 - I • Y T) * V T - 1 =
      ∫ t in 0..T, star (U t) * (K t * Y t - Y t * G t) * V t := by sorry
