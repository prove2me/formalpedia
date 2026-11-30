-- Prove2me | Theorems.hex_37.hex_7f.Thm_OAI_Problem313_unitQuantile_mem_Ioo
-- name    : OAI.Problem313.unitQuantile_mem_Ioo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:51:57.692741+00:00
-- url     : https://prove2.me/theorems/377f6077-b7ed-4213-9db5-91b5e6281c91
-- title:
--   Quantiles of a continuous distribution function lie strictly inside
-- statement:
--   Let $\mu:\mathbb{R}\to\mathbb{R}$ be continuous with $\mu(0)=0$ and $\mu(1)=1$, and $0<a<1$. Then the quantile $q_\mu(a)=\inf\{p\in[0,1]:a\le\mu(p)\}$ satisfies
--   $$
--   0<q_\mu(a)<1 .
--   $$
--
--   For a nontrivial increasing graph property, the threshold densities $q(\varepsilon)$ and $q(1-\varepsilon)$ are interior points of $[0,1]$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/Quantile.lean#L42-L56

import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype
import Definitions.hex_99.hex_aa.Def_OAI_Combinatorics_SharpThreshold_ProjectionIdentities
import Definitions.hex_2f.hex_bd.Def_OAI_Combinatorics_SharpThreshold_FourierProjection
import Definitions.hex_64.hex_91.Def_OAI_Combinatorics_SharpThreshold_FourierOptionExpectation
import Definitions.hex_c7.hex_b4.Def_OAI_Combinatorics_SharpThreshold_Quantile

open OAI OAI.Problem313

theorem OAI.Problem313.unitQuantile_mem_Ioo {μ : ℝ → ℝ} {a : ℝ}
    (hμ : Continuous μ) (h0 : μ 0 = 0) (h1 : μ 1 = 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    unitQuantile μ a ∈ Set.Ioo (0 : ℝ) 1 := by sorry
