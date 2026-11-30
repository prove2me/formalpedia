-- Prove2me | Theorems.hex_15.hex_7f.Thm_OAI_LeanBlast_CourtadeKumar_le_add_initial_gap_of_deriv_le_on_above
-- name    : OAI.LeanBlast.CourtadeKumar.le_add_initial_gap_of_deriv_le_on_above
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:36:51.743417+00:00
-- url     : https://prove2.me/theorems/157f4d99-1177-47ea-b30e-711f3d486cb6
-- title:
--   A comparison principle: an initial gap $\delta$ persists when $f'\le g'$ wherever $f\ge g$
-- statement:
--   Let $f,g,f',g':\mathbb{R}\to\mathbb{R}$ and $a,b,\delta\in\mathbb{R}$ with $\delta\ge0$. Assume that $f$ and $g$ have derivatives $f'(t)$ and $g'(t)$ at every $t\in[a,b]$, that $f(a)\le g(a)+\delta$, and that
--   $$
--   g(t)\le f(t)\ \Longrightarrow\ f'(t)\le g'(t)\qquad(t\in[a,b)).
--   $$
--   Then
--   $$
--   f(t)\le g(t)+\delta\qquad\text{for all }t\in[a,b].
--   $$
--
--   This ODE-type comparison principle bounds the information quantity along the noise semigroup by an explicit comparison function, given control of the derivatives only where the comparison is tight.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/Comparison.lean#L25-L59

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
import Definitions.hex_a9.hex_c1.Def_OAI_InformationTheory_BooleanNoise_CubeVariance
import Definitions.hex_51.hex_f4.Def_OAI_InformationTheory_BooleanNoise_NormalizedPair
import Definitions.hex_f9.hex_47.Def_OAI_InformationTheory_BooleanNoise_PerspectiveLogTrapezoid
import Definitions.hex_79.hex_87.Def_OAI_InformationTheory_BooleanNoise_PerspectiveCalculus
import Definitions.hex_f6.hex_9a.Def_OAI_InformationTheory_BooleanNoise_PerspectiveInequality
import Definitions.hex_ca.hex_cd.Def_OAI_InformationTheory_BooleanNoise_Comparison

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set Filter MeasureTheory
open scoped Topology BigOperators

theorem OAI.LeanBlast.CourtadeKumar.le_add_initial_gap_of_deriv_le_on_above
    {f g f' g' : ℝ → ℝ} {a b δ : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hderiv : ∀ t ∈ Ico a b, g t ≤ f t → f' t ≤ g' t)
    (hδ : 0 ≤ δ) (ha : f a ≤ g a + δ) :
    ∀ t ∈ Icc a b, f t ≤ g t + δ := by sorry
