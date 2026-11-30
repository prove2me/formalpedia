-- Prove2me | Theorems.hex_0d.hex_42.Thm_OAI_Problem313_graphQuantile_width_of_variance_bound
-- name    : OAI.Problem313.graphQuantile_width_of_variance_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:54:00.413299+00:00
-- url     : https://prove2.me/theorems/0d42680d-d24f-4292-ac53-e1d22ad5ebf9
-- title:
--   Threshold width from a variance–influence inequality
-- statement:
--   For a graph property $f$ on $n$ labelled vertices and $0<p<1$, let $\hat f(S)$ be the $p$-biased Fourier coefficients of $[f]$ over edge sets $S$, $I_e^p(f)$ the probability that edge $e$ is pivotal, and $I^p(f)=\sum_eI_e^p(f)$. An edge touches a vertex block $B$ if it has an endpoint in $B$. Let $f$ be increasing and nontrivial, $C\ge0$ and $0<\varepsilon<\frac12$, and suppose $\mathrm{Var}_p(f)\le C\,I^p(f)$ for all $p\in(0,1)$. With $q(a)=\inf\{p\in[0,1]:\mu_p(f)\ge a\}$,
--   $$
--   q(1-\varepsilon)-q(\varepsilon)\le4C\log\frac1{2\varepsilon} .
--   $$
--
--   This is the analytic deduction from the variance bound to the sharp threshold. The rest of the proof only has to establish the variance bound with $C=2^{17}/(\log n)^2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/SharpThreshold.lean#L12-L49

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

theorem OAI.Problem313.graphQuantile_width_of_variance_bound {n : ℕ} {f : GraphConfig n → Bool}
    {C ε : ℝ} (hC : 0 ≤ C)
    (hmono : IncreasingGraphProperty f) (hnt : NontrivialGraphProperty f)
    (hε : 0 < ε) (hεhalf : ε < (1 / 2 : ℝ))
    (hvariance : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      graphVariance p f ≤ C * totalInfluence p f) :
    graphQuantile (1 - ε) f - graphQuantile ε f ≤
      (4 * C) * Real.log (1 / (2 * ε)) := by sorry
