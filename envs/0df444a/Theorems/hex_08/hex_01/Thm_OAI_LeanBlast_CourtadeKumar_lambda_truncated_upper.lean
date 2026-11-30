-- Prove2me | Theorems.hex_08.hex_01.Thm_OAI_LeanBlast_CourtadeKumar_lambda_truncated_upper
-- name    : OAI.LeanBlast.CourtadeKumar.lambda_truncated_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:34:13.968384+00:00
-- url     : https://prove2.me/theorems/0801578f-eefa-4768-bd02-ea26e52c928b
-- title:
--   Truncated upper bounds for $(1-z^k)\lambda(z)$
-- statement:
--   Let $\lambda(z)=-\log(1-z)/z$, with $\lambda(0)=1$, and let $0\le z<1$ and $k,m\in\mathbb{N}$. Then
--   $$
--   (1-z^k)\lambda(z)\le\sum_{j<k}\frac{z^j}{j+1}-\sum_{j<m}\Bigl(\frac{z^{k+j}}{j+1}-\frac{z^{j+k}}{j+k+1}\Bigr).
--   $$
--
--   Each subtracted term is nonnegative, so taking more terms ($m$ larger) gives sharper explicit upper bounds for $(1-z^k)\lambda(z)$. These feed polynomial certificates for the $\lambda$-inequalities.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/PerspectiveInequality.lean#L35-L54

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

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open scoped BigOperators Topology
open Set Filter

theorem OAI.LeanBlast.CourtadeKumar.lambda_truncated_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k m : ℕ) :
    (1 - z ^ k) * lambda z ≤
      (∑ j ∈ Finset.range k, z ^ j / ((j : ℝ) + 1)) -
      ∑ j ∈ Finset.range m,
        (z ^ k * (z ^ j / ((j : ℝ) + 1)) -
          z ^ (j + k) / ((j : ℝ) + k + 1)) := by sorry
