-- Prove2me | Theorems.hex_44.hex_b7.Thm_OAI_LeanBlast_CourtadeKumar_weighted_series_gap_hasSum
-- name    : OAI.LeanBlast.CourtadeKumar.weighted_series_gap_hasSum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:25:19.313073+00:00
-- url     : https://prove2.me/theorems/44b71296-ec35-412e-a2f7-9d967f9134b6
-- title:
--   Series expansion of a weighted Jensen gap
-- statement:
--   Let $\iota$ be a finite index set, $c:\mathbb{N}\to\mathbb{R}$, $p:\mathbb{N}\to\mathbb{N}$ and $F:\mathbb{R}\to\mathbb{R}$. Let $w,x:\iota\to\mathbb{R}$ and $y\in\mathbb{R}$, and suppose
--   $$
--   F(x_i)=\sum_jc_j\,x_i^{p_j}\quad(\text{each }i),\qquad F(y)=\sum_jc_j\,y^{p_j}
--   $$
--   as convergent series. Then
--   $$
--   \sum_j2c_j\Bigl(\sum_iw_ix_i^{p_j}-y^{p_j}\Bigr)=2\Bigl(\sum_iw_iF(x_i)-F(y)\Bigr),
--   $$
--   the left side converging.
--
--   Applied to $F=\psi$, with $c_j$ its positive coefficients and $p_j=2j+2$, this writes a Jensen gap of $\psi$ as a series of power-mean gaps, each nonnegative when $y$ is the weighted mean.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/JensenGaps.lean#L101-L119

import Mathlib
import Definitions.hex_fa.hex_06.Def_CourtadeKumar
import Definitions.hex_d3.hex_3c.Def_OAI_Combinatorics_GotsmanLinial_Model__CourtadeKumar
import Definitions.hex_3a.hex_d9.Def_OAI_Combinatorics_GotsmanLinial_Statement__CourtadeKumar
import Definitions.hex_ac.hex_83.Def_OAI_InformationTheory_BooleanNoise_Basic
import Definitions.hex_d5.hex_22.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise
import Definitions.hex_3b.hex_60.Def_OAI_InformationTheory_BooleanNoise_Statement
import Definitions.hex_0a.hex_a3.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars
import Definitions.hex_83.hex_ab.Def_OAI_InformationTheory_BooleanNoise_FiniteDistribution
import Definitions.hex_bd.hex_83.Def_OAI_InformationTheory_BooleanNoise_Attainment
import Definitions.hex_7a.hex_7a.Def_OAI_InformationTheory_BooleanNoise_Rearrangement
import Definitions.hex_da.hex_60.Def_OAI_InformationTheory_BooleanNoise_CurvatureCertificates
import Definitions.hex_ad.hex_86.Def_OAI_InformationTheory_BooleanNoise_ComparisonEstimates
import Definitions.hex_fc.hex_d7.Def_OAI_InformationTheory_BooleanNoise_InverseScalars
import Definitions.hex_de.hex_95.Def_OAI_InformationTheory_BooleanNoise_EntropySeries
import Definitions.hex_c6.hex_2a.Def_OAI_InformationTheory_BooleanNoise_EntropyBounds
import Definitions.hex_27.hex_70.Def_OAI_InformationTheory_BooleanNoise_MediumCurvature
import Definitions.hex_65.hex_17.Def_OAI_InformationTheory_BooleanNoise_CurvatureBounds
import Definitions.hex_28.hex_4e.Def_OAI_InformationTheory_BooleanNoise_LRegularity
import Definitions.hex_cb.hex_1a.Def_OAI_InformationTheory_BooleanNoise_SemigroupFlow
import Definitions.hex_3d.hex_1d.Def_OAI_InformationTheory_BooleanNoise_CubeSplits
import Definitions.hex_82.hex_f7.Def_OAI_InformationTheory_BooleanNoise_PairEntropy
import Definitions.hex_56.hex_cc.Def_OAI_InformationTheory_BooleanNoise_LambdaScalars
import Definitions.hex_73.hex_bc.Def_OAI_InformationTheory_BooleanNoise_JensenGaps

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open scoped BigOperators
universe u
variable {ι : Type u} [Fintype ι]

theorem OAI.LeanBlast.CourtadeKumar.weighted_series_gap_hasSum (c : ℕ → ℝ) (p : ℕ → ℕ) (F : ℝ → ℝ)
    (w x : ι → ℝ) (y : ℝ)
    (hx : ∀ i, HasSum (fun j => c j * (x i) ^ (p j)) (F (x i)))
    (hy : HasSum (fun j => c j * y ^ (p j)) (F y)) :
    HasSum (fun j => 2 * c j * ((∑ i, w i * (x i) ^ (p j)) - y ^ (p j)))
      (2 * ((∑ i, w i * F (x i)) - F y)) := by sorry
