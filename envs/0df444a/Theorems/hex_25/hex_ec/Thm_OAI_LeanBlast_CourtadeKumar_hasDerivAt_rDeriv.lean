-- Prove2me | Theorems.hex_25.hex_ec.Thm_OAI_LeanBlast_CourtadeKumar_hasDerivAt_rDeriv
-- name    : OAI.LeanBlast.CourtadeKumar.hasDerivAt_rDeriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:05:34.122163+00:00
-- url     : https://prove2.me/theorems/25ecb168-de5f-4502-aa4f-76e7faecd378
-- title:
--   The expression $r''$ is the derivative of $r'$ on $(0,\log2)$
-- statement:
--   Let $\psi(v)=\frac{1+v}{2}\log(1+v)+\frac{1-v}{2}\log(1-v)$, a strictly increasing bijection $[0,1]\to[0,\log2]$ with inverse $\psi^{-1}$, and $h(v)=\log2-\psi(v)$. Let $r(s)=w\operatorname{artanh}w$ with $w=\psi^{-1}(s)$. For $s>0$ let $r'(s)=1+\frac{w}{(1-w^2)\operatorname{artanh}w}$ and $r''(s)=\frac{(1+w^2)\operatorname{artanh}w-w}{(1-w^2)^2(\operatorname{artanh}w)^3}$. For $s\le0$, $r'(s)=2$ and $r''(s)=\frac43$. For every $s\in(0,\log2)$, the function $r'$ is differentiable at $s$ with
--   $$
--   \frac{d}{ds}r'(s)=r''(s).
--   $$
--
--   Together with $r'$ being the derivative of $r$, this gives the second-order regularity of $r$ needed for convexity arguments.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/InverseRegularity.lean#L43-L55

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

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set Filter
open scoped Topology

theorem OAI.LeanBlast.CourtadeKumar.hasDerivAt_rDeriv {s : ℝ} (hs : s ∈ Ioo 0 ell) :
    HasDerivAt rDeriv (rSecondDeriv s) s := by sorry
